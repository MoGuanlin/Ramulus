import re
import sys
from fractions import Fraction
from math import comb, cos, floor, sin
from multiprocessing import get_all_start_methods, get_context
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx, fmpq, fmpq_mpoly_ctx

ctx.prec = 160
N = 24
RATE = 256
STEP = arb(1)/RATE
SLACK = arb(2)**-30
PI = arb.pi()
HERE = Path(__file__).resolve().parent
NUMERIC = HERE.parent/'lean/DelaunayDirect/NumericInterface'
COEFFICIENTS = HERE/'direct/section07/coefficients.txt'


def num(x):
    x = Fraction(x)
    return arb(fmpq(x.numerator, x.denominator))


def hull(a, b): return arb(a).union(arb(b))
def inside(x, a, b): return bool(x > num(a)) and bool(x < num(b))
def halves(x): return [hull(x.lower(), x.mid()), hull(x.mid(), x.upper())]


class Dual:
    __slots__ = 'v', 'g'

    def __init__(self, v, g): self.v, self.g = v, g
    def chain(self, v, m): return Dual(v, [m*a for a in self.g])
    def __neg__(self): return Dual(-self.v, [-a for a in self.g])

    def __add__(self, o):
        if isinstance(o, Dual):
            return Dual(self.v+o.v, [a+b for a, b in zip(self.g, o.g)])
        return Dual(self.v+o, self.g)
    __radd__ = __add__
    def __sub__(self, o): return self + (-o)
    def __rsub__(self, o): return (-self) + o

    def __mul__(self, o):
        if isinstance(o, Dual):
            return Dual(self.v*o.v, [a*o.v + self.v*b for a, b in zip(self.g, o.g)])
        return Dual(self.v*o, [a*o for a in self.g])
    __rmul__ = __mul__

    def inv(self):
        i = 1/self.v
        return self.chain(i, -i*i)

    def __truediv__(self, o): return self*(o.inv() if isinstance(o, Dual) else 1/arb(o))
    def __rtruediv__(self, o): return self.inv()*o
    def sin(self): return self.chain(self.v.sin(), self.v.cos())
    def cos(self): return self.chain(self.v.cos(), -self.v.sin())

    def sqrt(self):
        r = self.v.sqrt()
        return self.chain(r, 1/(2*r))

    def asin(self): return self.chain(self.v.asin(), 1/(1 - self.v*self.v).sqrt())


def root_c(x): return (1 - x*x).sqrt()
def F(U, c, s, x): return (1 - U*x*c)/root_c(x) + U*root_c(x)*s
def Fz(U, c, s, x): return U*(x*s/root_c(x) + root_c(x)*c)
def denom(U, c, s, x): return 1 + 2*x*x - U*(3*x*c + (1 - x*x)*s)
def G(U, c, s, x): return (1 - x*x)*(1 - U*(x*c + s))/denom(U, c, s, x)


def Fx(U, c, s, x):
    e = root_c(x)
    return (x - U*c - U*x*(1 - x*x)*s)/(e*e*e)


def fval(U, c, s, x): return F(U, c, s, x) - x*Fx(U, c, s, x)


def G_partials(U, c, s, x):
    b, a, h = 1 - x*x, 1 - U*(x*c + s), denom(U, c, s, x)
    g = b*a/h
    return ((-2*x*a - U*b*c - g*(4*x - U*(3*c - 2*x*s)))/h,
            (-b*(x*c + s) + g*(3*x*c + b*s))/h)


def taylor(U, th, x, n):
    ctx.cap = n + 1
    phase = arb_series([th, 1])
    c, s = phase.cos(), phase.sin()
    co = [x]
    for k in range(1, n + 1):
        ctx.cap = k
        co.append(G(U, c, s, arb_series(co))[k - 1]/k)
    ctx.cap = n + 1
    return arb_series(co), c, s


def variation(U, x, c, s, e0, v0):
    gx, gu = G_partials(U, c, s, x)
    e = gx.integral().exp()
    return e0*e, e*(v0 + (gu/e).integral())


def horner(co, u):
    r = co[-1]
    for a in reversed(co[:-1]):
        r = r*u + a
    return r


class Step:
    def __init__(self, U, th, x, span, var=False):
        phases = th + span
        c, s = phases.cos(), phases.sin()
        tube = x
        for _ in range(60):
            image = x + span*G(U, c, s, tube)
            if not image.is_finite():
                raise ArithmeticError('the denominator may vanish')
            if tube.contains(image):
                break
            tube = arb(image.mid(), image.rad()*arb(1.05) + arb(2)**-80)
        else:
            raise ArithmeticError('no a priori enclosure')
        tube = image
        self.th, self.span, self.tube = th, span, tube
        near, far = taylor(U, th, x, N), taylor(U, phases, tube, N + 1)
        ctx.cap = N + 2

        def join(a, b): return [a[k] for k in range(N + 1)] + [b[N + 1]]
        self.sigma = join(near[0], far[0])
        if var:
            gx, gu = G_partials(U, c, s, tube)
            e0 = (span*gx).exp()
            one, two = variation(U, *near, arb(1), arb(0)), variation(U, *far, e0, e0*(span*(gu/e0)))
            self.var = [join(a, b) for a, b in zip(one, two)]


def flow(U, th, x, targets, var=False):
    span, targets, out = hull(-SLACK, STEP + SLACK), list(targets), []
    e, v = arb(1), arb(0)
    while targets:
        st = Step(U, th, x, span, var)

        def values(u):
            assert span.contains(u)
            res = [horner(st.sigma, u)]
            if var:
                a, b = (horner(co, u) for co in st.var)
                res += [a*e, a*v + b]
            return res
        while targets and targets[0] - th < STEP:
            out.append(values(targets.pop(0) - th))
        end = values(STEP)
        x, th = end[0], th + STEP
        if var:
            e, v = end[1], end[2]
    return out


class Solution:
    def __init__(self, U, th, x, hi):
        self.origin, self.steps = th, []
        k, at, val = 0, th, x
        while not at > hi:
            self.steps.append(Step(U, at, val, hull(-SLACK, STEP + SLACK)))
            k, at, val = k + 1, th + (k + 1)*STEP, horner(self.steps[-1].sigma, STEP)

    def __call__(self, phases):
        a, b = phases.lower(), phases.upper()
        i, j = (max(0, floor(float(e - self.origin)*RATE)) for e in (a, b))
        out = None
        for k in range(i, j + 1):
            st = self.steps[k]
            left = a if k == i else self.origin + k*STEP
            right = b if k == j else self.origin + (k + 1)*STEP
            u = hull(left, right) - st.th
            assert st.span.contains(u)
            val = horner(st.sigma, u)
            out = val if out is None else out.union(val)
        return out


HYPOTHESES = {
    'ODERootData': """cos_D D_mem cos_signs box price_bracket initial ode state denom_neg
        contact balance stationary_p stationary_st matching""",
    'InitialNumericCert': """P_even J_reverse E_reverse J_odd K_eq Ay_eq neg_T_pos V_pos
        one_sub_fk_pos fixed_cone moving_cone""",
    'DirectLowerNumericCert': 'sigma_bounds sigma_late speed_bounds',
    'DirectUpperNumericCert': """trace.sigma_bounds trace.denom_lt trace.speed_bounds
        trace.j_pos trace.rho_bounds trace.projection_bound trace.sigma_p trace.sigma_q
        sectorTrace.gSecond_lt sectorTrace.jSecond_gt sectorTrace.alpha_lower
        sectorSpan.muSlope_bounds sectorCurvature.jSecondFactor_gt sectorCurvature.g_test
        sectorSupport.full sectorSupport.last wallSupport.Fx_s_add_price_cos_neg
        wallSupport.denom_s_neg wallSpan.logSlope_gt wallEndpoint.left_phase_neg
        wallCapHessian.first_neg wallCapHessian.det_pos wallCapTaylor
        profileDifferential.integral profileDifferential.value
        profileNegativeDifferential.low profileNegativeDifferential.high
        profileSimpleCorners.neg_left profileSimpleCorners.neg_middle
        profileSimpleCorners.pos_left profileSimpleCorners.pos_middle
        profileSimpleCorners.pos_right profileAffineContact.deltaSlope
        profileAffineContact.halfSecond profileAffineCells.delta profileAffineCells.rows
        profileCommonPhase.table1 profileCommonPhase.table2 profileCommonPhase.table3"""}
HYPOTHESES = [group + '.' + name for group, names in HYPOTHESES.items() for name in names.split()]
results = {}


def claim(group, names, ok, note=''):
    for name in names.split():
        assert group + '.' + name in HYPOTHESES and group + '.' + name not in results
        results[group + '.' + name] = bool(ok), note


def cover(test, a, b, pieces=1, limit=400000):
    w = (b - a)/pieces
    cells, n = [(a + w*i, a + w*(i + 1)) for i in range(pieces)], 0
    while cells:
        lo, hi = cells.pop()
        n += 1
        if n > limit:
            return False, f'stopped after {n} boxes'
        if not test(hull(lo, hi)):
            m = ((lo + hi)/2).mid()
            cells += [(lo, m), (m, hi)]
    return True, f'{n} boxes'


def cover_boxes(test, cells, limit=400000, weight=None):
    cells, n = list(cells), 0
    while cells:
        box = cells.pop()
        n += 1
        if n > limit:
            return False, n
        if not test(*box):
            k = max(range(len(box)), key=lambda i: float(box[i].rad())*(weight[i] if weight else 1))
            cells += [box[:k] + (h,) + box[k+1:] for h in halves(box[k])]
    return True, n


D = arb('0.7390851332151606416553120876738734')
for _ in range(4):
    D = (D - (D - D.cos())/(1 + D.sin())).mid()
eps = arb(10)**-45
claim('ODERootData', 'cos_D D_mem', bool((D - eps).cos() > D - eps) and bool((D + eps).cos() < D + eps)
      and inside(D - eps, 0, 1) and inside(D + eps, 0, 1), 'sign change of cos x - x')
D = arb(D, eps)
sinD, cosD = D.sin(), D.cos()
one, two = num('0.7390851332151605'), num('0.7390851332151607')
claim('ODERootData', 'cos_signs', bool(one < one.cos()) and bool(two.cos() < two))


def residual(U, s0, p, s, t, xq, xp):
    q = -p - s - t
    cq, sq, cp, sp = q.cos(), q.sin(), p.cos(), p.sin()
    fq, fp = fval(U, cq, sq, xq), fval(U, cp, sp, xp)
    dq, dp = -Fx(U, cq, sq, xq), -Fx(U, cp, sp, xp)
    a = s.asin() - t.asin()
    Nq = U*root_c(t)*sq + t*dq
    Np = -U*root_c(s)*sp - s*dp - Nq
    Ns = (1 - U*s*cp)/root_c(s) - fp - Nq
    Nt = -(1 - U*t*cq)/root_c(t) + fq - Nq
    return [a - s - t, a - U*(root_c(t)*cq - root_c(s)*cp) + t*fq - s*fp, Np,
            Ns*(-(1/root_c(t)) - 1) - Nt*(1/root_c(s) - 1),
            fval(U, cosD, -sinD, s0) + 1 - U*sinD]


def evaluate(tup, grad):
    U, s0, p, s, t = tup
    q = -p - s - t
    at_q, at_p = flow(U, -D, s0, [q, p], var=grad)
    if not grad:
        return residual(*tup, at_q[0], at_p[0])
    gq, gp = G(U, q.cos(), q.sin(), at_q[0]), G(U, p.cos(), p.sin(), at_p[0])
    zero, one = arb(0), arb(1)
    duals = [Dual(v, [one if i == j else zero for j in range(5)]) for i, v in enumerate(tup)]
    return residual(*duals, Dual(at_q[0], [at_q[2], at_q[1], -gq, -gq, -gq]),
                    Dual(at_p[0], [at_p[2], at_p[1], gp, zero, zero]))


BOX = ['1.5934986018461821', '0.87683692369486865', '-0.28390762454509216',
       '0.65354083008355601', '0.029354059313043454']
m = [num(b).mid() for b in BOX]
for _ in range(4):
    r = evaluate(m, True)
    inv = arb_mat([v.g for v in r]).inv()
    m = [(a - sum((inv[i, j]*r[j].v for j in range(5)), arb(0))).mid() for i, a in enumerate(m)]
Yinv = [[inv[i, j].mid() for j in range(5)] for i in range(5)]
X = [arb(a, arb(10)**-20) for a in m]
r0, jac = evaluate(m, False), [v.g for v in evaluate(X, True)]
root = []
for i in range(5):
    k = m[i] - sum((Yinv[i][j]*r0[j] for j in range(5)), arb(0))
    for j in range(5):
        k += (int(i == j) - sum((Yinv[i][l]*jac[l][j] for l in range(5)), arb(0)))*(X[j] - m[j])
    root.append(k)
claim('ODERootData', 'contact balance stationary_p stationary_st matching', all(X[i].contains_interior(root[i]) for i in range(5)),
      'U_* = ' + root[0].str(25, radius=True))
claim('ODERootData', 'box', all(abs(root[i] - num(BOX[i])) < num('1e-11') for i in range(5)))
claim('ODERootData', 'price_bracket', inside(root[0], '1.59349860184618', '1.59349860184619'))
U, sigma0, p, s_, t_ = root
q = -p - s_ - t_
sol = Solution(U, -D, sigma0, p)


def along(test, a=-D, b=p, pieces=32):
    return cover(lambda z: bool(test(z, sol(z), z.cos(), z.sin())), a, b, pieces)


claim('ODERootData', 'initial ode', True, f'{len(sol.steps)} steps')
claim('ODERootData', 'state', *along(lambda z, x, c, s: x > 0 and x < 1))
claim('ODERootData', 'denom_neg', *along(lambda z, x, c, s: denom(U, c, s, x) < 0))


def jet(z, x):
    c, s = z.cos(), z.sin()
    fp = -Fx(U, c, s, x)
    return F(U, c, s, x) + x*fp, fp, (fp - Fz(U, c, s, x))/x


def jets(z):
    f0, f1, f2 = jet(z, sol(z))
    if z.rad() > arb(2)**-60:
        m = z.mid()
        g0, g1, _ = jet(m, sol(m))
        f1 = f1.intersection(g1 + f2*(z - m))
        f0 = f0.intersection(g0 + f1*(z - m))
    return f0, f1, f2


def gj(z, js=None):
    f0, f1, f2 = js or jets(z)
    c, s = U*z.cos(), U*z.sin()
    return f0 + 1 + s, f1 + c, f2 - s, f0 - 1 - s, f1 - c, f2 + s


def part_lower():
    claim('DirectLowerNumericCert', 'sigma_bounds', *along(lambda z, x, c, s: inside(x, '0.55', '0.89')))
    claim('DirectLowerNumericCert', 'sigma_late', *along(lambda z, x, c, s: x < num('0.65'), q, p))
    claim('DirectLowerNumericCert', 'speed_bounds', *along(lambda z, x, c, s: inside(G(U, c, s, x), -1, 0)))


def part_trace():
    def on(test):
        def full(z, x, c, s):
            f = jets(z)
            return test(z, x, c, s, f, gj(z, f))
        return along(full)
    claim('DirectUpperNumericCert', 'trace.sigma_bounds', *along(lambda z, x, c, s: inside(x, '0.55', '0.89')))
    claim('DirectUpperNumericCert', 'trace.denom_lt', *along(lambda z, x, c, s: denom(U, c, s, x) < num('-0.25')))
    claim('DirectUpperNumericCert', 'trace.speed_bounds', *along(lambda z, x, c, s: inside(G(U, c, s, x), -1, 0)))
    claim('DirectUpperNumericCert', 'trace.j_pos', *on(lambda z, x, c, s, f, v: v[3] > 0))
    claim('DirectUpperNumericCert', 'trace.rho_bounds', *on(lambda z, x, c, s, f, v: inside(f[1]/(U*c), '0.60', '0.94')))
    claim('DirectUpperNumericCert', 'trace.projection_bound', *on(lambda z, x, c, s, f, v: num('0.25') < f[2] + f[1]*s/c))
    claim('DirectUpperNumericCert', 'trace.sigma_p', inside(sol(p), '0.5611', '0.5612'))
    claim('DirectUpperNumericCert', 'trace.sigma_q', inside(sol(q), '0.6352', '0.6353'))


def part_sector_trace():
    def on(test): return along(lambda z, x, c, s: test(gj(z)))
    claim('DirectUpperNumericCert', 'sectorTrace.gSecond_lt', *on(lambda v: v[2] < 2*v[1]))
    claim('DirectUpperNumericCert', 'sectorTrace.jSecond_gt', *on(lambda v: 2*(-v[4]) < v[5]))
    claim('DirectUpperNumericCert', 'sectorTrace.alpha_lower', *on(lambda v: num('0.8') < 1 - v[0]*v[2]/v[1]**2))


FACT = [arb(1)]
for i in range(1, 40):
    FACT.append(FACT[-1]*i)
TERMS = 14
ROWS = [[1/FACT[2*k + 1] for k in range(TERMS + 1)],
        [1/FACT[2*k] for k in range(TERMS + 1)],
        [1/FACT[2*k + 3] for k in range(TERMS + 1)],
        [(2*k + 2)/FACT[2*k + 3] for k in range(TERMS + 1)],
        [-(k + 1)*(2*k + 4)/FACT[2*k + 5] for k in range(TERMS + 1)]]


def quotients(L):
    v = L*L/4
    if v < 0 or not v < 1:
        v = v.intersection(hull(0, 1))
    out = []
    for row in ROWS:
        tail = abs(row[TERMS]).upper()*v.abs_upper()**TERMS
        out.append(horner([a if k % 2 == 0 else -a for k, a in enumerate(row[:TERMS])], v) + arb(0, tail))
    return v, out


class Span:
    def __init__(self, L):
        v, (A, d, J, K, Kv) = quotients(L)
        X = (1 + A)*J + (A/d)**2
        Y = A*(K + 1/d**3)
        Yv = -K*(K + 1/d**3)/2 + A*(Kv + 3*A/(2*d**4))
        self.chi = chi = (1 - v*X).sqrt()
        self.R0 = X/(4*(1 + chi)**2)
        self.H0 = H0 = chi*X/(2*Y)
        self.mu = L*H0
        self.slope = chi - H0*(1 + v*Y/chi**2 + 2*v*Yv/Y)


def part_sector_span():
    claim('DirectUpperNumericCert', 'sectorSpan.muSlope_bounds',
          *cover(lambda L: inside(Span(L).slope, '0.28', '0.51'), arb(0), num('0.684'), 64))


def alpha(w):
    v = gj(w)
    return v[0]/v[1], 1 - v[0]*v[2]/v[1]**2


L_star = s_ + t_


def phase_of(level, w):
    mid = level.mid()
    for _ in range(6):
        a, slope = alpha(w)
        w = (w - (a - mid)/slope).mid()
        w = max(min(w, q.lower()), (-D).upper())
    e = (abs(level - alpha(w)[0])/num('0.8')).upper()
    lo, hi = w - e, w + e
    return hull((-D) if lo < -D else lo, q if hi > q else hi)


def span_of(level, L):
    mid = level.mid()
    for _ in range(6):
        S = Span(L)
        L = (L - (S.mu - mid)/S.slope).mid()
        L = max(min(L, L_star.lower()), arb(0))
    e = (abs(level - Span(L).mu)/num('0.28')).upper()
    lo, hi = L - e, L + e
    return hull(0 if lo < 0 else lo, L_star if hi > L_star else hi)


def second_factor(w, S, L, v=None):
    g, gs, gss = (v or gj(w))[:3]
    ps = S.slope/(1 - g*gss/gs**2)
    return S.R0/(1 + ps)*(gs/S.H0 + L*gss*ps)


def part_sector_curvature():
    def pair(L):
        S, M = Span(L), Span(L.mid())
        level = S.mu.intersection(M.mu + S.slope*(L - L.mid()))
        w = phase_of(level, (-D + L.mid()*(q + D)/L_star).mid())
        return S, w, gj(w)

    def factor(L):
        S, w, v = pair(L)
        return 2*L*S.R0*v[1] < second_factor(w, S, L, v)

    def second(L):
        S, w, v = pair(L)
        z = -w - L
        gp = 2*U*z.cos() - L*L*S.R0*v[1]
        return bool(0 < gp) and bool(L*second_factor(w, S, L, v) - 2*U*z.sin() < 2*gp)
    claim('DirectUpperNumericCert', 'sectorCurvature.jSecondFactor_gt', *cover(factor, arb(0), L_star, 64))
    claim('DirectUpperNumericCert', 'sectorCurvature.g_test', *cover(second, arb(0), L_star, 64))


def wall_angles(L):
    h = L/2
    a = (h/h.cos()).asin()
    return a + h, a - h


def part_wall():
    claim('DirectUpperNumericCert', 'wallSupport.Fx_s_add_price_cos_neg',
          *cover(lambda z: Fx(U, z.cos(), z.sin(), s_) + U*z.cos() < 0, p, D, 32))
    claim('DirectUpperNumericCert', 'wallSupport.denom_s_neg', *cover(lambda z: denom(U, z.cos(), z.sin(), s_) < 0, p, D, 32))

    def log_slope(L):
        b, e = wall_angles(L)
        return ((1 - b.cos())*e.cos()/e.sin() - (1 + e.cos())*b.cos()/b.sin())/(b.cos() + e.cos())
    claim('DirectUpperNumericCert', 'wallSpan.logSlope_gt', *cover(lambda L: 2 < log_slope(L), num('0.682'), num('1.024'), 32))

    def left(z, x, c, s):
        b, e = wall_angles(-p - z)
        return gj(z)[4] + 2*U*e.sin()/b.sin() < 0
    claim('DirectUpperNumericCert', 'wallEndpoint.left_phase_neg', *along(left, -D, q))


CELLS = 16384
delta = (D + q)/CELLS


def value_row(z, j, b):
    c, s = z.cos(), z.sin()
    return [j, 2*b, -2 + 2*U*s, 4*U*c - 2*b, -(2 + 2*U*s + j)]


def slope_row(z, b, d):
    c, s = z.cos(), z.sin()
    return [-b, -2*d, 2*U*c, -4*U*s + 2*d, -(2*U*c - b)]


def bernstein_matrix(l, h):
    return [[sum((fmpq(comb(i, n)*comb(j, n), comb(4, n))*l**(j - n)*(h - l)**n
                  for n in range(min(i, j) + 1)), fmpq(0)) for j in range(5)] for i in range(5)]


def times(M, row): return [sum((arb(e)*a for e, a in zip(line, row)), arb(0)) for line in M]


def split_left(c):
    out, row = [c[0]], c
    while len(row) > 1:
        row = [(a + b)/2 for a, b in zip(row, row[1:])]
        out.append(row[0])
    return out


def split_right(c): return split_left(c[::-1])[::-1]


def bernstein_cover(test, n, rows):
    if test(*rows):
        return True
    return n > 0 and (bernstein_cover(test, n - 1, [split_left(r) for r in rows])
                      and bernstein_cover(test, n - 1, [split_right(r) for r in rows]))


FULL = bernstein_matrix(fmpq(0), fmpq(3, 8))
FIRST = bernstein_matrix(fmpq(0), fmpq(305, 1000))
SECOND = bernstein_matrix(fmpq(305, 1000), fmpq(3, 8))
SHIFT = hull(-5*delta, 0)


def value_test(a, b): return all(x + SHIFT*y > 0 for x, y in zip(a, b))
def slope_test(b): return all(y > 0 for y in b)


def support_node(i, guess):
    w = -D + i*delta
    v = gj(w)
    return w, span_of(v[0]/v[1], guess), v


def support_cells(first, last):
    good = bracket = 0
    guess = (first*L_star/CELLS).mid()
    here = support_node(first, guess)
    for i in range(first, last):
        after = support_node(i + 1, min((here[1] + 3*delta).mid(), L_star.lower()))
        w, L = hull(here[0], after[0]), hull(here[1], after[1])
        z = -w - L
        if i < 16256 and U*z.sin() > 1 and U*z.cos() > 1:
            good, bracket, here = good + 1, bracket + 1, after
            continue
        S, S0, v, v0 = Span(L), Span(here[1]), gj(w), here[2]
        r0 = here[1]**2*S0.R0
        a = value_row(-here[0] - here[1], r0*v0[0], r0*v0[1])
        b = slope_row(z, L*L*S.R0*v[1], L*second_factor(w, S, L, v))
        if i < 16256:
            ok = bernstein_cover(value_test, 4, [times(FULL, a), times(FULL, b)])
        else:
            ok = (bernstein_cover(value_test, 4, [times(FIRST, a), times(FIRST, b)])
                  and bernstein_cover(slope_test, 4, [times(SECOND, b)]))
        good, here = good + ok, after
    return good, bracket


def part_support(first, last):
    good, bracket = support_cells(first, last)
    return 'support', first, last, good, bracket


scale = p + num('0.75')


def cap_phase(x): return num('-0.75') + scale*x


def weights(L):
    b, e = wall_angles(L)
    cb, sb, ce, se = b.cos(), b.sin(), e.cos(), e.sin()
    w = cb + ce
    b1, e1 = (1 + ce)/w, (1 - cb)/w
    a2 = (sb*b1**2 + se*e1**2)/w
    return sb, se, cb*b1, ce*e1, cb*a2 - sb*b1**2, ce*a2 - se*e1**2


def hessian_test(x, y):
    th, xi = cap_phase(x), cap_phase(y)
    P, Q = jets(th), jets(xi)
    S, T, S1, T1, S2, T2 = weights(-th - xi)
    g, gs, gss = gj(xi, Q)[:3]
    j, js, jss = gj(th, P)[3:]
    d = T2*(P[0] + Q[0] + U*(xi.sin() - th.sin()))
    u, v, w, r = S1*js, T1*gs, S*jss, T*gss
    a, b, c = d + 2*u - w, d + u - v, d - 2*v + r
    return a, a*c - b*b


def part_hessian(first, last):
    good = [0, 0]
    for i in range(first, last):
        x = hull(num('0.999') + arb(i)/16000, num('0.999') + arb(i + 1)/16000)
        for k in range(32):
            y0 = num(Fraction(1504193851830589, 2*10**15)) + arb(k)/16000
            y = hull(y0, y0 + arb(1)/16000)
            good[0] += cover_boxes(lambda a, b: bool(hessian_test(a, b)[0] < 0), [(x, y)], 2000)[0]
            good[1] += cover_boxes(lambda a, b: bool(hessian_test(a, b)[1] > 0), [(x, y)], 2000)[0]
    return ('hessian', first, last, *good)


ORDER = 13


def forward_node(j): return p if j == 512 else -D + j*(D - num('0.2838'))/512


class Table:
    def __init__(self):
        self.ok = bool(-D + 511*(D - num('0.2838'))/512 < p) and bool(p < num('-0.2838'))
        start, r = num('0.87683692369486865'), num('1e-11')
        self.z = [forward_node(j) for j in range(513)]
        self.lo, self.hi = [(start - r).lower()], [(start + r).upper()]
        self.M, self.lower, self.upper = [], [], []
        for i in range(512):
            a, b, lo, hi = self.z[i], self.z[i + 1], self.lo[i], self.hi[i]
            step, phases = b - a, hull(a, b)
            tube = hull(lo - step, hi + step)
            c, s = phases.cos(), phases.sin()
            speed, den, gw = G(U, c, s, tube), denom(U, c, s, tube), G_partials(U, c, s, tube)[0]
            self.ok &= bool(speed > -1) and bool(speed < 1) and bool(den < 0) and gw.is_finite()
            co = taylor(U, a, (lo + hi)/2, ORDER - 1)[0]
            last = taylor(U, phases, tube, ORDER)[0][ORDER]
            co = [co[k] for k in range(ORDER)] + [last]
            low, up, M = [x.lower() for x in co], [x.upper() for x in co], gw.upper()
            e = (M*step).exp()*(hi - lo)/2
            self.lo.append((horner(low, step) - e).lower())
            self.hi.append((horner(up, step) + e).upper())
            self.M.append(M), self.lower.append(low), self.upper.append(up)
        self.ok &= all(x.is_finite() for x in self.lo + self.hi)

    def cell(self, i, l, r):
        z = self.z[i]
        u, v = l - z, r - z
        u = u if u > 0 else hull(0, 0) if u < 0 else hull(0, u.abs_upper())
        w = self.z[i + 1] - z
        v = v if v < w else w if v > w else v.union(w)
        M, half = self.M[i], (self.hi[i] - self.lo[i])/2
        e = (M*u).union(M*v).upper().exp()*half
        lo, hi, a, b = arb(0), arb(0), arb(1), arb(1)
        for k in range(ORDER + 1):
            m, n = self.lower[i][k], self.upper[i][k]
            x, y = a*m, b*m
            lo += x if x < y else y if y < x else x.union(y)
            x, y = a*n, b*n
            hi += x if x > y else y if y > x else x.union(y)
            a, b = a*u, b*v
        return (lo - e).lower(), (hi + e).upper()

    def query(self, l, r):
        i = max(0, min(511, int(float((l + D)/(self.z[1] - self.z[0]))) - 1))
        j = max(0, min(511, int(float((r + D)/(self.z[1] - self.z[0]))) + 1))
        out = None
        while i > 0 and not self.z[i] < l:
            i -= 1
        while j < 511 and not self.z[j + 1] > r:
            j += 1
        for k in range(i, j + 1):
            if self.z[k] > r or self.z[k + 1] < l:
                continue
            pair = self.cell(k, l, r)
            out = hull(*pair) if out is None else out.union(hull(*pair))
        return out


def read_plan(text):
    text = text.strip()
    out, stack, at = [], [(Fraction(0), Fraction(1), Fraction(0), Fraction(1))], 0
    while stack:
        a, b, c, d = stack.pop()
        k = text[at]
        at += 1
        if k == 'x':
            stack += [((a + b)/2, b, c, d), (a, (a + b)/2, c, d)]
        elif k == 'y':
            stack += [(a, b, (c + d)/2, d), (a, b, c, (c + d)/2)]
        else:
            assert k in 'ehdmc'
            out.append((k, a, b, c, d))
    assert at == len(text)
    return out


def smaller(x, y): return x if x < y else y if y < x else x.union(y)
def larger(x, y): return x if x > y else y if y > x else x.union(y)


def state_jet(z, w):
    c, s = z.cos(), z.sin()
    e = root_c(w)
    f1 = -Fx(U, c, s, w)
    f0 = F(U, c, s, w) + w*f1
    if z.rad() > arb(2)**-60 or w.rad() > arb(2)**-60:
        zm, wm = z.mid(), w.mid()
        cm, sm = zm.cos(), zm.sin()
        m1 = -Fx(U, cm, sm, wm)
        m0 = F(U, cm, sm, wm) + wm*m1
        dw = -denom(U, c, s, w)/e**5
        dz = -(U*s - U*w*(1 - w*w)*c)/e**3
        f1 = f1.intersection(m1 + dz*(z - zm) + dw*(w - wm))
        f0 = f0.intersection(m0 + (Fz(U, c, s, w) + w*dz)*(z - zm) + w*dw*(w - wm))
    return f0, f1


class Cover:
    def __init__(self, table):
        self.table, self.states, self.lost = table, {}, []

    def side(self, a, b):
        if (a, b) not in self.states:
            l, r = cap_phase(num(a)), cap_phase(num(b))
            lo, hi = larger(l, -D), smaller(r, p)
            z = hull(lo, hi)
            w = self.table.query(l, r)
            f0, f1 = state_jet(z, w)
            self.states[a, b] = z, f0, f1, lo, hi
        return self.states[a, b]

    def value_gradient(self, a, b, c, d):
        th, f0, f1, alo, ahi = self.side(a, b)
        xi, g0, g1, clo, chi = self.side(c, d)
        L = hull(-ahi - chi, smaller(-alo - clo, num('1.1')))
        S, T, S1, T1 = weights(L)[:4]
        ct, st, cx, sx = th.cos(), th.sin(), xi.cos(), xi.sin()
        j, js, g, gs = f0 - 1 - U*st, f1 - U*ct, g0 + 1 + U*sx, g1 + U*cx
        w = S1*j - T1*g
        return T*g - S*j, scale*(w - S*js), scale*(w + T*gs)

    def base(self, x, y):
        tx, ty = cap_phase(num(x)), cap_phase(num(y))
        return bool(-D <= tx) and bool(-D <= ty) and bool(-tx - ty <= num('1.1'))

    def leaf(self, k, a, b, c, d):
        if k == 'h':
            return (a >= Fraction(999, 1000) and b <= 1 and c >= Fraction(1504193851830589, 2*10**15)
                    and d <= Fraction(1508193851830589, 2*10**15))
        if k == 'e':
            tx, ty = cap_phase(num(b)), cap_phase(num(d))
            return bool(tx < -D) or bool(ty < -D) or bool(-tx - ty > num('1.1'))
        if k == 'd':
            return self.value_gradient(a, b, c, d)[0] < 0
        x, y, part = ((a + b)/2, (c + d)/2, 2) if k == 'm' else (b, d, 1)
        if not self.base(x, y):
            return False
        _, gx, gy = self.value_gradient(a, b, c, d)
        V = self.value_gradient(x, x, y, y)[0]
        return V + abs(gx)*num((b - a)/part) + abs(gy)*num((d - c)/part) < 0


def part_cover(first, last):
    C, good, lost = Cover(TABLE), 0, []
    for k in range(first, last):
        try:
            ok = C.leaf(*PLAN[k])
        except ValueError:
            ok = False
        good += bool(ok)
        if not ok:
            lost.append((k, PLAN[k][0]))
    return 'cover', first, last, good, lost[:50]


H = U*sinD
d_ = (U*cosD - U*sigma0*(1 - sigma0**2)*sinD - sigma0)/root_c(sigma0)**3/(U*D)
P0 = (H - 1)/d_**2
END = PI/2 + D
PC = [P0] + [num(c) for c in ('0.165', '0.078', '0.065', '0.16', '0.20')]


def poly(t):
    P, P1 = horner(PC, t), horner([k*PC[k] for k in range(1, 6)], t)
    P2 = horner([k*(k - 1)*PC[k] for k in range(2, 6)], t)
    r = d_ - t
    return (H*(1 + t) - 1 - r*r*P, H + 2*r*P - r*r*P1, -2*P + 4*r*P1 - r*r*P2)


def grid(a, b, i, k):
    w = (b - a)/2**k
    return hull(a + w*i, a + w*(i + 1)), a + w*(2*i + 1)/2, w/2


def plan_leaves(t, i=0, j=0, k=0):
    if isinstance(t, str):
        return [(i, j, k, t)]
    ll, lh, hl, hh = t
    return (plan_leaves(ll, 2*i, 2*j, k + 1) + plan_leaves(lh, 2*i, 2*j + 1, k + 1)
            + plan_leaves(hl, 2*i + 1, 2*j, k + 1) + plan_leaves(hh, 2*i + 1, 2*j + 1, k + 1))


def selected_plan():
    v, i = 'value', 'integral'
    q = (v, v, v, v)
    r = (q, q, q, q)
    return plan_leaves((
        (v, v, v, q),
        (q, (v, i, v, i), q, (v, i, v, i)),
        ((v, v, v, q),
         (v, v, q, q),
         (q, (v, v, q, q), r, r),
         ((v, v, q, q), r, r, r)),
        ((q, q, (v, v, v, q), (v, q, q, q)),
         (q,
          (v, i, q, i),
          (q, q, (v, v, q, q), r),
          ((v, v, q, q),
           (q, i, (v, q, q, q),
            (q, i, (v, q, q, q), (q, i, q, (q, i, q, (v, i, v, v))))),
           (q, (v, q, q, q), q, (v, q, v, v)),
           (r, ((q, q, v, q), r, q, q), (q, q, v, v), q))),
         (r, r, (q, q, v, v), (q, q, v, v)),
         ((r, (q, q, q, v), q, q),
          ((q, q, v, v), (q, v, v, v), q, q),
          q,
          q))))


def profile_F(a, t):
    ca, sa = a.cos(), a.sin()
    Q, Q1, Q2 = poly(t)
    Y = (U*U - Q1*Q1).sqrt()
    return (ca*Q + ca*(ca - t)*Q1 - 1 + sa*(1 - ca*t)*Y,
            (ca*(ca - t) - sa*(1 - ca*t)*Q1/Y)*Q2 - sa*ca*Y,
            -sa*Q - sa*(2*ca - t)*Q1 + (ca*(1 - ca*t) + sa*sa*t)*Y)


def part_differential():
    plan = selected_plan()
    kinds = {'integral': [0, 0], 'value': [0, 0]}
    for i, j, k, kind in plan:
        a, a0, ra = grid(arb(0), PI/2, i, k)
        t, t0, rt = grid(arb(0), d_, j, k)
        if kind == 'integral':
            ok = cover_boxes(lambda x, y: bool(profile_F(x, y)[1] < 0), [(a, t)], 5000)[0]
        else:
            centre = profile_F(a0, t0)[0]

            def test(x, y):
                _, FT, FA = profile_F(x, y)
                return bool(abs(FA)*ra + abs(FT)*rt < centre)
            ok = cover_boxes(test, [(a, t)], 5000)[0]
        kinds[kind][0] += ok
        kinds[kind][1] += 1
    for kind, (good, n) in kinds.items():
        claim('DirectUpperNumericCert', 'profileDifferential.' + kind, good == n, f'{good} of {n} boxes of the plan')


def neg_F(a, t, m, pt):
    ca, sa = a.cos(), a.sin()
    s4 = sa*sa*sa*sa
    slope = 1 + s4*sa*(pt - 1)
    return -1*sa + (1 + ca*t)*(U*U - slope*slope).sqrt() + ca*s4*((ca + t)*(pt - 1) - 6*m)


def mean_value(fun, *xs):
    n = len(xs)
    out = fun(*(Dual(x, [arb(int(i == j)) for j in range(n)]) for i, x in enumerate(xs)))
    mids = [x.mid() for x in xs]
    return out.v.intersection(fun(*mids) + sum((g*(x - m) for g, x, m in zip(out.g, xs, mids)), arb(0)))


def part_negative():
    knot = 1/num('1.074')
    for name, floor_, slopes, rows in (
            ('low', '0.0009', ('1.07', '1.238'),
             [(arb(0), arb(0)), (num('0.637'), num('0.238')*num('0.637'))]),
            ('high', '0.010', ('-1.074', '1.074'),
             [(num('0.636'), num('0.074')*num('1.636')), (knot, num('0.074')*(1 + knot)), (arb(1), arb(0))])):
        ok, boxes = True, 0
        for pt in slopes:
            for t, m in rows:
                good, note = cover(lambda a: mean_value(lambda x: neg_F(x, t, m, num(pt)), a) > num(floor_),
                                   arb(0), PI/2, 32, 40000)
                ok &= good
                boxes += int(note.split()[-2])
        claim('DirectUpperNumericCert', 'profileNegativeDifferential.' + name, ok, f'{boxes} boxes')


def steps(b):
    lo, hi = arb(0), arb(1)
    left, right = b.lower(), b.upper()
    target = hull(left - left.sin(), right - right.sin())
    for _ in range(6):
        m = (lo + hi)/2
        w = 1 + hull(lo, hi).cos()
        if not w > 0:
            raise ValueError
        x = m + (target - m - m.sin())/w
        lo, hi = larger(lo, x.lower()).lower(), smaller(hi, x.upper()).upper()
    return hull(lo, hi)


def cuts(t, i=0, n=0):
    return [(i, n)] if t == 'leaf' else cuts(t[0], 2*i, n + 1) + cuts(t[1], 2*i + 1, n + 1)


def corner_plans():
    leaf = 'leaf'
    two = (leaf, leaf)
    four = (two, two)
    eight = (four, four)
    left_prefix = (eight, (((two, leaf)), two))
    p1, q1 = (four, two), (leaf, (leaf, (leaf, two)))
    r1 = (two, (two, (two, q1)))
    p2 = (leaf, two)
    p3 = ((left_prefix, eight), (eight, four))
    return {'neg_left': ((((left_prefix, p1), p1), p1), (four, (two, (two, (two, r1))))),
            'neg_middle': (eight, (four, (p2, (p2, (two, (two, (two, p2))))))),
            'pos_left': ((p3, (eight, (four, (two, leaf)))), (eight, eight)),
            'pos_middle': leaf,
            'pos_right': ((((((two, leaf)), leaf), two), four), (four, (four, (p2, (two, (two, p2))))))}


def part_corners():
    h2 = 2 + 2*H

    def inside_pi(x): return bool(x > 0) and bool(x < PI)
    rows = {
        'neg_left': ('0.1', '1.1', lambda b, a: num('0.013') < U*(b - a + D).sin() - H - a.sin()/b.sin()*h2),
        'neg_middle': ('1.1', '1.4', lambda b, a: bool(num('1.238') < U*(b - a).sin())
                       and bool(num('0.053') < U*(b - a).sin() - 1 - a.sin()/b.sin()*num('2.037'))),
        'pos_left': ('0.1', '0.6', lambda b, a: 0 < (1 - d_)*(U*(b - a + D).sin() - 1) - a.sin()/b.sin()*h2),
        'pos_middle': ('1.1', PI/2, lambda b, a: inside_pi(b - a - D)),
        'pos_right': (PI/2, END, lambda b, a: inside_pi(b - a - D)
                      and bool(num('0.14') < U*(b - a - D).sin() - 1 + num('0.33')*b.sin()**5))}
    for name, tree in corner_plans().items():
        l, h, test = rows[name]
        l, h = (x if isinstance(x, arb) else num(x) for x in (l, h))
        leaves = cuts(tree)
        good = 0
        for i, n in leaves:
            b = grid(l, h, i, n)[0]
            good += cover_boxes(lambda x, y: bool(test(x, y)), [(b, steps(b))], 5000)[0]
        claim('DirectUpperNumericCert', 'profileSimpleCorners.' + name, good == len(leaves), f'{good} of {len(leaves)} cells')


class Match:
    def __init__(self, b):
        left, right = b.lower(), b.upper()
        target = hull(left - left.sin(), right - right.sin())
        assert target >= 0 and target < 1 + arb(1).sin()
        t, e = float(target.mid()), 0.5
        for _ in range(8):
            e -= (e + sin(e) - t)/(1 + cos(e))
        e = arb(e)
        for _ in range(2):
            e = (e - (e + e.sin() - target.mid())/(1 + e.cos())).mid()
        assert e >= 0 and e <= 1
        gap = (abs(e + e.sin() - target)/(1 + arb(1).cos())).upper()
        self.e = e = hull(larger(e - gap, arb(0)).lower(), smaller(e + gap, arb(1)).upper())
        cb, sb, ce, se = b.cos(), b.sin(), e.cos(), e.sin()
        e1 = (1 - cb)/(1 + ce)
        e2 = (sb + se*e1**2)/(1 + ce)
        self.L, self.L1, self.L2 = b - e, 1 - e1, -e2
        self.k = k = se/sb
        self.k1 = k1 = (e1*ce - k*cb)/sb
        self.k2 = (e2*ce - e1**2*se - 2*k1*cb + k*sb)/sb


BETA = num('0.49')
h0 = (END - num('1.4'))/32768
T7 = [d_*i/7 for i in range(8)]
CORR = [sum((PC[j]*d_**(j + 2)*comb(5 - j, i - j)/comb(7, i) for j in range(6) if j <= i), arb(0))
        for i in range(8)]
TAIL = [169, 309, 607, 1198, 2360, 4812, 9803, 16229]


class Affine:
    def __init__(self, x):
        z = -D + BETA*x
        self.m = m = Match(END - x)
        self.g, self.gs, self.gss = gj(z)[:3]
        arg = m.L + z
        ca, sa = arg.cos(), arg.sin()
        self.Delta = U*sa - H
        self.Delta1 = U*ca*(BETA - m.L1)
        self.Delta2 = U*(ca*m.L2 - sa*(BETA - m.L1)**2)
        self.start = self.Delta - m.k*self.g
        self.deriv = self.Delta1 + m.k1*self.g - m.k*BETA*self.gs

    def c_second(self):
        m = self.m
        return ((1 + d_)*self.Delta2 - m.k2*self.g + 2*m.k1*BETA*self.gs - m.k*BETA**2*self.gss)


def leaf_tests(n, c):
    while n:
        if not all(x > 0 for x in split_left(c)):
            return False
        n, c = n - 1, split_right(c)
    return all(x > 0 for x in c)


def part_affine(first, last):
    one = two = 0
    left = Affine(first*h0)
    for i in range(first, last):
        after = Affine((i + 1)*h0)
        cell = Affine(hull(i*h0, (i + 1)*h0))
        if i < 96:
            one += bool(cell.Delta1 > 0) and bool(cell.Delta1 < num('0.58'))
            two += bool(cell.c_second()/2 > num('0.230'))
        else:
            Delta = cell.Delta.intersection(left.Delta + cell.Delta1*hull(0, h0))
            one += bool(Delta > 0)
            row = []
            for j in range(8):
                a = (CORR[j] + left.start + T7[j]*left.Delta).lower()
                m = (cell.deriv + T7[j]*cell.Delta1).lower()
                row.append(a + smaller(arb(0), h0*m))
            two += leaf_tests(sum(i < n for n in TAIL), row)
        left = after
    return 'affine', first, last, one, two


def read_table(text, name):
    body = re.search(r'def ' + name + r' : Fin \d+ → Plan :=\s*\[(.*?)\]\.get', text, re.S)[1]
    tokens = re.findall(r'φ\s*\d+|⧓|[(),]', re.sub(r'/-.*?-/', '', body, flags=re.S))
    at = 0

    def atom():
        nonlocal at
        tok = tokens[at]
        at += 1
        if tok == '(':
            t = tree()
            assert tokens[at] == ')'
            at += 1
            return t
        return int(tok[1:])

    def tree():
        nonlocal at
        t = atom()
        if at < len(tokens) and tokens[at] == '⧓':
            at += 1
            return (t, tree())
        return t

    def leaves(t, i=0, n=0):
        return [(i, n, t)] if isinstance(t, int) else leaves(t[0], 2*i, n + 1) + leaves(t[1], 2*i + 1, n + 1)
    rows = [leaves(tree())]
    while at < len(tokens):
        assert tokens[at] == ','
        at += 1
        rows.append(leaves(tree()))
    return rows


def common_data():
    phase = [-D + (p + D)*i/64 if i <= 64 else p + (D - p)*(i - 64)/64 for i in range(129)]
    cost = [gj(phase[i])[0] if i <= 64 else 2 + 2*H if i == 128 else 2 + 2*U*phase[i].sin() + num('0.037')
            for i in range(129)]
    knots = []
    for j in range(65):
        if j <= 32:
            t = d_*j/32
            knots.append((t, poly(t)[0]))
        else:
            z = phase[2*(j - 32)]
            f0, f1, _ = jets(z)
            t = f1/(U*z.cos())
            knots.append((t, f0 - t*U*z.sin()))
    return phase, cost, knots


def phase_value(phase, cost, knot, reflected, b, a):
    t, V = knot
    w = b.sin()**5 if reflected else arb(1)
    return (1 - t)*(U*(b - a + phase).sin() - 1) - a.sin()/b.sin()*cost + w*(V - t)


def phase_slope(phase, cost, knot, reflected, b, a):
    t, V = knot
    cb, sb, ca = b.cos(), b.sin(), a.cos()
    eb = (1 - cb)/(1 + ca)
    kb = (eb*ca - a.sin()/sb*cb)/sb
    out = (1 - t)*(U*(b - a + phase).cos()*(1 - eb)) - kb*cost
    return out + 5*(V - t)*sb*sb*sb*sb*cb if reflected else out


def part_common(name):
    text = (NUMERIC/'UpperProfileCommonPhaseCells.lean').read_text(encoding='utf-8')
    phase, cost, knots = common_data()
    l, h, reflected, size = {'table1': (num('0.6'), num('1.1'), False, 32),
                             'table2': (num('1.1'), PI/2, False, 64),
                             'table3': (PI/2, END, True, 32)}[name]
    rows = read_table(text, name)
    assert len(rows) == size
    good = n = 0
    for j, row in enumerate(rows):
        for i, depth, ph in row:
            b, centre, radius = grid(l, h, i, depth)
            e0, e = steps(centre), steps(b)
            ok = True
            for knot in knots[j:j + 2]:
                data = phase[ph], cost[ph], knot, reflected
                B = phase_value(*data, centre, e0).lower()
                M = ((B - num('0.0001'))/radius).lower()*(1 - arb(2)**-60)
                ok = ok and bool(num('0.0001') < B - radius*M) and cover_boxes(
                    lambda x, y: bool(abs(mean_value(lambda u, v: phase_slope(*data, u, v), x, y)) < M),
                    [(b, e)], 2000)[0]
            good, n = good + ok, n + 1
    return 'common', name, good, n


def chebyshev(n, x):
    out = [x**0, x]
    while len(out) <= n:
        out.append(2*x*out[-1] - out[-2])
    return out


def initial_reading(numbers):
    ring = fmpq_mpoly_ctx.get(('t', 'k', 'y'))
    t, k, y = ring.gens()
    zero, feed = 0*t, iter(numbers)

    def block(terms):
        return sum((fmpq(next(feed), 10**10)*x for x in terms), zero)
    bias = k*(100 - 43*t**2)/108
    R = (1 + bias)/2
    ct, ck, cx = chebyshev(9, 2*t - 1), chebyshev(10, k), chebyshev(7, 2*y - 1)
    P = block(ct[i]*ck[j] for i in range(10) for j in range(0, 11, 2))
    J = block(ck[j]*cx[m] for j in range(1, 10, 2) for m in range(1, 8, 2))
    E = block(ct[i]*ck[j]*cx[m] for i in range(10) for j in range(11) for m in range(8)
              if (j + m) % 2 == 0 and i + j + m <= 24)
    G_ = block(ct[i]*ck[j]*cx[m] for i in range(9) for j in range(10) for m in range(7)
               if (i + j + m) % 2 == 0 and i + j + m <= 21)
    x = R*y
    A = (k + (1 - t)*(1 - bias)*(fmpq(27, 25) + t*P)
         + t*(1 - x)*(J.compose(t, k, x) + (1 - t)*E.compose(t, k, x)) + t*(1 - t)*(1 - y)*G_)
    Ay = A.derivative('y')
    T = R*A.derivative('t') - y*R.derivative('t')*Ay
    K = R*A.derivative('k') - y*R.derivative('k')*Ay
    V, rest_V = divmod(K, t)
    H_, rest_H = divmod(Ay, t)
    identities = {'P_even': P.compose(t, -k, y) == P,
                  'J_reverse': J.compose(t, -k, 1 - y) == J,
                  'E_reverse': E.compose(t, -k, 1 - y) == E,
                  'J_odd': J.compose(t, -k, y) == -J,
                  'K_eq': rest_V == 0 and K == t*V,
                  'Ay_eq': rest_H == 0 and Ay == t*H_}
    identities = {name: ok and next(feed, None) is None for name, ok in identities.items()}
    s, delta_, d = (1 + t**2)/2, (1 - t**2)/2, t*(1 - x)
    u = A + y*Ay
    vR = -s*T + (s + k*delta_)*V + x*delta_*H_
    W = s - delta_*A + y*(-(t*s)*T + (k*delta_ - s)*K - delta_*(1 - x)*Ay)
    return identities, {'neg_T_pos': [-T], 'V_pos': [V], 'one_sub_fk_pos': [1 - y*K],
                        'fixed_cone': [R*u, vR, R], 'moving_cone': [d*u, W, d]}


def rotate(T, dims):
    dims = dims[1:] + dims[:1]
    return arb_mat(dims[0], dims[1]*dims[2], T.transpose().entries()), dims


def halving(n):
    left = [[fmpq(comb(i, j), 2**i) for j in range(n + 1)] for i in range(n + 1)]
    return (arb_mat([[arb(c) for c in row] for row in left]),
            arb_mat([[arb(c) for c in row[::-1]] for row in left[::-1]]))


class Bernstein:
    def __init__(self, polys):
        t, k, y = polys[0].context().gens()
        polys = [f.compose(t, 2*k - 1, y) for f in polys]
        self.dims = tuple(max(f.degrees()[i] for f in polys) + 1 for i in range(3))
        self.halves = [halving(n - 1) for n in self.dims]
        self.start = []
        for f in polys:
            a, b, c = self.dims
            row = [arb(0)]*(a*b*c)
            for (i, j, l), v in f.to_dict().items():
                row[(int(i)*b + int(j))*c + int(l)] = arb(v)
            T, dims = arb_mat(a, b*c, row), self.dims
            for n in self.dims:
                M = arb_mat([[arb(fmpq(comb(i, j), comb(n - 1, j))) for j in range(n)] for i in range(n)])
                T, dims = rotate(M*T, dims)
            self.start.append(T)

    def split(self, Ts, axis):
        out = ([], [])
        for T in Ts:
            dims = self.dims
            for _ in range(axis):
                T, dims = rotate(T, dims)
            for side, M in zip(out, self.halves[axis]):
                X, e = M*T, dims
                for _ in range((3 - axis) % 3):
                    X, e = rotate(X, e)
                side.append(X)
        return out

    def axis(self, Ts):
        a, b, c = self.dims
        rows = [[float(x) for x in T.entries()] for T in Ts]
        best = []
        for step in (b*c, c, 1):
            size = 0.0
            for r in rows:
                if step == 1:
                    size += max((abs(r[i + 1] - r[i]) for i in range(len(r) - 1) if (i + 1) % c), default=0)
                elif step == c:
                    size += max((abs(r[i + c] - r[i]) for i in range(len(r) - c) if (i // c + 1) % b), default=0)
                else:
                    size += max((abs(r[i + step] - r[i]) for i in range(len(r) - step)), default=0)
            best.append(size)
        return best.index(max(best))


def positive(Ts): return all(x > 0 for x in Ts[0].entries())


def in_cone(Ts):
    for a, b, r in zip(*(T.entries() for T in Ts)):
        if not r >= 0:
            return False
        square = a*a if b <= 0 else a*a + b*b
        if not 160000*square <= 408321*r*r:
            return False
    return True


def part_reading(name, path):
    B = READING[name]
    Ts = B.start
    for axis, side in path:
        Ts = B.split(Ts, axis)[side]
    test = positive if len(Ts) == 1 else in_cone
    stack, n = [(Ts, 0)], 0
    while stack:
        Ts, depth = stack.pop()
        n += 1
        if test(Ts):
            continue
        if n > 3000 or depth > 40:
            return 'reading', name, 0, n
        stack += [(X, depth + 1) for X in B.split(Ts, B.axis(Ts))]
    return 'reading', name, 1, n


def run(job):
    part, args = job
    known = set(results)
    value = globals()[part](*args)
    return value, {name: r for name, r in results.items() if name not in known}


def run_all(jobs):
    if 'fork' in get_all_start_methods():
        with get_context('fork').Pool(4) as pool:
            return pool.map(run, jobs, chunksize=1)
    return [run(job) for job in jobs]


def chunks(a, b, size): return [(i, min(i + size, b)) for i in range(a, b, size)]


def job_list():
    jobs = [('part_reading', (name, ((0, a), (1, b), (0, c), (1, e))))
            for name in ('fixed_cone', 'moving_cone') for a in (0, 1) for b in (0, 1) for c in (0, 1) for e in (0, 1)]
    jobs += [('part_reading', (name, ())) for name in ('neg_T_pos', 'V_pos', 'one_sub_fk_pos')]
    jobs += [('part_support', c) for c in chunks(0, 16256, 1016) + [(16256, 16384)]]
    jobs += [('part_affine', c) for c in [(0, 96)] + chunks(96, 32768, 2042)]
    jobs += [('part_cover', c) for c in chunks(0, len(PLAN), 920)]
    jobs += [('part_hessian', c) for c in chunks(0, 16, 4)]
    jobs += [('part_common', (name,)) for name in ('table1', 'table2', 'table3')]
    return jobs + [(part, ()) for part in (
        'part_lower', 'part_trace', 'part_sector_trace', 'part_sector_span', 'part_sector_curvature',
        'part_wall', 'part_differential', 'part_negative', 'part_corners')]


def main():
    global PLAN, TABLE, READING
    PLAN = read_plan((NUMERIC/'wall_cap_cover.tree').read_text())
    TABLE = Table()
    identities, polys = initial_reading([int(x) for x in COEFFICIENTS.read_text().split()])
    READING = {name: Bernstein(f) for name, f in polys.items()}
    values = {}
    for value, records in run_all(job_list()):
        results.update(records)
        if value:
            values.setdefault(value[0], []).append(value[1:])
    for name, ok in identities.items():
        claim('InitialNumericCert', name, ok, 'polynomial identity')
    for name in polys:
        rows = [v for v in values['reading'] if v[0] == name]
        claim('InitialNumericCert', name, all(v[1] for v in rows), f'{sum(v[2] for v in rows)} boxes')
    full, last = ([v for v in values['support'] if (v[0] < 16256) == first] for first in (True, False))
    n = sum(v[2] for v in full)
    claim('DirectUpperNumericCert', 'sectorSupport.full', n == 16256, f'{n} of 16256 cells')
    n = sum(v[2] for v in last)
    claim('DirectUpperNumericCert', 'sectorSupport.last', n == 128, f'{n} of 128 cells')
    for name, i in (('first_neg', 2), ('det_pos', 3)):
        n = sum(v[i] for v in values['hessian'])
        claim('DirectUpperNumericCert', 'wallCapHessian.' + name, n == 512, f'{n} of 512 cells')
    start = (bool(TABLE.lo[0] <= num('0.87683692369486865') - num('1e-11'))
             and bool(num('0.87683692369486865') + num('1e-11') <= TABLE.hi[0]))
    n = sum(v[2] for v in values['cover'])
    claim('DirectUpperNumericCert', 'wallCapTaylor', start and TABLE.ok and n == len(PLAN),
          f'512 steps, {n} of {len(PLAN)} leaves')
    for names, first in (('deltaSlope halfSecond', True), ('delta rows', False)):
        rows = [v for v in values['affine'] if (v[0] < 96) == first]
        size = 96 if first else 32672
        for name, i in zip(names.split(), (2, 3)):
            n = sum(v[i] for v in rows)
            claim('DirectUpperNumericCert', ('profileAffineContact.' if first else 'profileAffineCells.') + name,
                  n == size, f'{n} of {size} cells')
    for name, good, n in values['common']:
        claim('DirectUpperNumericCert', 'profileCommonPhase.' + name, good == n, f'{good} of {n} leaves')
    for name in HYPOTHESES:
        ok, note = results.get(name, (False, 'no check'))
        print(f'{"proved" if ok else "NOT PROVED"}  {name:59s} {note}'.rstrip())
    good = sum(results.get(name, (False,))[0] for name in HYPOTHESES)
    print(f'{"PASS" if good == len(HYPOTHESES) else "FAIL"} {good} of {len(HYPOTHESES)} hypotheses proved')
    return good != len(HYPOTHESES)


if __name__ == '__main__':
    sys.exit(main())
