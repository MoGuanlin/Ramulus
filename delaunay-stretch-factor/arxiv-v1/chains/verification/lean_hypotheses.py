import re
import sys
from fractions import Fraction
from math import floor
from pathlib import Path

from flint import arb, arb_mat, arb_series, ctx, fmpq

LEAN = Path(__file__).resolve().parents[1]/'lean'
ctx.prec = 160
N = 24
RATE = 256
STEP = arb(1)/RATE
SLACK = arb(2)**-30


def num(x):
    x = Fraction(x)
    return arb(fmpq(x.numerator, x.denominator))


def hull(a, b): return arb(a).union(arb(b))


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


def d(x): return (1 - x*x).sqrt()
def F(U, c, s, x): return (1 - U*x*c)/d(x) + U*d(x)*s
def H(U, c, s, x): return 1 + 2*x*x - U*(3*x*c + (1 - x*x)*s)
def G(U, c, s, x): return (1 - x*x)*(1 - U*(x*c + s))/H(U, c, s, x)


def Fx(U, c, s, x):
    e = d(x)
    return (x - U*c - U*x*(1 - x*x)*s)/(e*e*e)


def fval(U, c, s, x): return F(U, c, s, x) - x*Fx(U, c, s, x)
def lambda_at(U, c, s, x): return -Fx(U, c, s, x)/(U*c)
def lamd(c, s, x, l): return (l - d(x))/x + (l - 1/d(x))*(s/c)


def G_partials(U, c, s, x):
    b, a, h = 1 - x*x, 1 - U*(x*c + s), H(U, c, s, x)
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


def rail(x, c, s, w0):
    e = d(x)
    w = w0*(-(1/x).integral()).exp()
    return [w] + [(w*r).integral() for r in (1/(x*e), c/e - e*s/x, s/e + e*c/x)]


def horner(co, u):
    r = co[-1]
    for a in reversed(co[:-1]):
        r = r*u + a
    return r


class Step:
    def __init__(self, U, th, x, span, var=False, rails=False):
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
        if rails:
            one, two = rail(*near, arb(1)), rail(*far, (-span/tube).exp())
            self.rails = [join(a, b) for a, b in zip(one, two)]


def flow(U, th, x, targets, var=False, rails=False):
    span, targets, out = hull(-SLACK, STEP + SLACK), list(targets), []
    e, v, state = arb(1), arb(0), (arb(1), arb(0), arb(0), arb(0))
    while targets:
        st = Step(U, th, x, span, var, rails)

        def values(u):
            assert span.contains(u)
            res = [horner(st.sigma, u)]
            if var:
                a, b = (horner(co, u) for co in st.var)
                res += [a*e, a*v + b]
            if rails:
                w, m, dx, dy = (horner(co, u) for co in st.rails)
                res += [(state[0]*w, state[1] + state[0]*m, state[2] + state[0]*dx, state[3] + state[0]*dy)]
            return res
        while targets and targets[0] - th < STEP:
            out.append(values(targets.pop(0) - th))
        end = values(STEP)
        x, th = end[0], th + STEP
        if var:
            e, v = end[1], end[2]
        if rails:
            state = end[-1]
    return out


class Solution:
    def __init__(self, U, th, x, lo, hi):
        self.origin, self.steps = th, {}
        k, at, val = 0, th, x
        while not at > hi:
            self.steps[k] = st = Step(U, at, val, hull(-SLACK, STEP + SLACK))
            k, at, val = k + 1, th + (k + 1)*STEP, horner(st.sigma, STEP)
        k, at, val = -1, th, x
        while not at < lo:
            self.steps[k] = st = Step(U, at, val, hull(-STEP - SLACK, SLACK))
            k, at, val = k - 1, th + k*STEP, horner(st.sigma, -STEP)

    def __call__(self, phases):
        a, b = phases.lower(), phases.upper()
        i, j = (floor(float(e - self.origin)*RATE) for e in (a, b))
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
    'ODERootData': """D_mem cos_D box U_bracket initial ode J_zero N_zero Np_zero stationary
        matching""",
    'LowerNumericCertificate': """rail_control_check rail_G_check initial_angle_check
        repeat_angle_check initial_short_length_check initial_long_length_check
        initial_long_x_check initial_switch_radius_check initial_next_width_check
        repeat_short_length_check repeat_long_length_check repeat_long_projection_check
        repeat_switch_radius_check repeat_next_width_check query_margin_check
        restart_height_check terminal_trial_check terminal_residual_check""",
    'UpperNumericCertificate': """ode G_neg lamd_pos margin leading_pos H_zero_pos H_one_neg
        left_check right_check line_slope_check poly_slope_tip_check line_tip_check even_check
        mixed_check poly_box_check line_box_check small_y_check central_first_check
        central_second_angle_check central_second_box_check local_right_check local_cell_check
        outward_min_check outward_max_check outward_line_check outward_poly_check
        outward_analytic_check"""}
HYPOTHESES = [group + '.' + name for group, names in HYPOTHESES.items() for name in names.split()]
results = {}


def claim(group, names, ok, note=''):
    for name in names.split():
        assert group + '.' + name in HYPOTHESES and group + '.' + name not in results
        results[group + '.' + name] = bool(ok), note


def inside(x, a, b): return bool(x > num(a)) and bool(x < num(b))


def cover(test, a, b, pieces=1, limit=400000):
    w = (b - a)/pieces
    cells, n = [(a + w*i, a + w*(i + 1)) for i in range(pieces)], 0
    while cells:
        lo, hi = cells.pop()
        n += 1
        if n > limit:
            return False, n
        if not test(hull(lo, hi)):
            m = ((lo + hi)/2).mid()
            cells += [(lo, m), (m, hi)]
    return True, n


def mean_value(fun, x):
    m = x.mid()
    v = fun(Dual(x, [arb(1)]))
    return (fun(m) + v.g[0]*(x - m)).intersection(v.v)


D = arb('0.7390851332151606416553120876738734')
for _ in range(4):
    D = (D - (D - D.cos())/(1 + D.sin())).mid()
eps = arb(10)**-45
claim('ODERootData', 'D_mem cos_D', bool((D - eps).cos() > D - eps) and bool((D + eps).cos() < D + eps)
      and inside(D - eps, 0, 1) and inside(D + eps, 0, 1), 'sign change of cos x - x')
D = arb(D, eps)
sinD, cosD = D.sin(), D.cos()


def residual(U, s0, p, s, t, xq, xp):
    q = -p - s - t
    cq, sq, cp, sp = q.cos(), q.sin(), p.cos(), p.sin()
    fq, fp = fval(U, cq, sq, xq), fval(U, cp, sp, xp)
    dq, dp = -Fx(U, cq, sq, xq), -Fx(U, cp, sp, xp)
    a = s.asin() - t.asin()
    Np = -U*(d(t)*sq + d(s)*sp) - t*dq - s*dp
    Ns = 1/d(s) - U*(d(t)*sq + s/d(s)*cp) - t*dq - fp
    Nt = -1/d(t) - U*(d(t)*sq - t/d(t)*cq) + fq - t*dq
    return [a - s - t, a - U*(d(t)*cq - d(s)*cp) + t*fq - s*fp, Np,
            Ns*(-1/d(t) - 1) - Nt*(1/d(s) - 1),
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
krawczyk = all(X[i].contains_interior(root[i]) for i in range(5))
claim('ODERootData', 'J_zero N_zero Np_zero stationary matching', krawczyk,
      'U_* = ' + root[0].str(25, radius=True))
claim('ODERootData', 'box', all(abs(root[i] - num(BOX[i])) < num('1e-11') for i in range(5)))
claim('ODERootData', 'U_bracket', inside(root[0], '1.59349860184618', '1.59349860184619'))
U, sigma0, p, s_, t_ = root
q = -p - s_ - t_

sol = Solution(U, -D, sigma0, num('-0.8125'), num('0.3125'))
at_q, at_p = sol(q), sol(p)


def on_rootphases(T):
    x, c, s = sol(T), T.cos(), T.sin()
    return x > 0 and x < 1 and H(U, c, s, x) < 0


ok, n = cover(on_rootphases, -D, p, 32)
claim('ODERootData', 'initial ode', ok, f'{n} boxes')


def lam(T): return lambda_at(U, T.cos(), T.sin(), sol(T))
def f(T): return fval(U, T.cos(), T.sin(), sol(T))
def smooth_a(z): return 1 + f(-z) - U*z.sin()


def grid(test):
    def on(T):
        x, c, s = sol(T), T.cos(), T.sin()
        return bool(test(T, x, c, s))
    ok, n = cover(on, num('-0.812'), num('0.312'), 64)
    return ok, f'{n} boxes'


def margin(T, x, c, s):
    m = T.mid()
    return f(m) - 1 - U*m.sin() + (T - m)*(-Fx(U, c, s, x) - U*c) > num('0.005')


claim('UpperNumericCertificate', 'ode', *grid(lambda T, x, c, s: x > 0 and x < 1 and H(U, c, s, x) < 0))
claim('UpperNumericCertificate', 'G_neg', *grid(lambda T, x, c, s: G(U, c, s, x) < 0))
claim('UpperNumericCertificate', 'lamd_pos', *grid(lambda T, x, c, s: lamd(c, s, x, lambda_at(U, c, s, x)) > 0))
claim('UpperNumericCertificate', 'margin', *grid(margin))
claim('UpperNumericCertificate', 'leading_pos', *grid(lambda T, x, c, s: 2 + U*s > 0))
claim('UpperNumericCertificate', 'H_zero_pos', *grid(lambda T, x, c, s: H(U, c, s, arb(0)) > 0))
claim('UpperNumericCertificate', 'H_one_neg', *grid(lambda T, x, c, s: H(U, c, s, arb(1)) < 0))
b_star = lam(num('-0.81'))
claim('UpperNumericCertificate', 'left_check', inside(b_star, '0.499', '0.5'))
claim('UpperNumericCertificate', 'right_check', bool(lam(num('0.31')) > 1))

A1, A2, A3, A4, A5 = (num(k) for k in ('1.23426', '0.00289', '-0.08949', '-0.00161', '-0.05408'))
def Q(v): return v*(A1 + v*(A2 + v*(A3 + v*(A4 + v*A5))))
def Qd(v): return A1 + v*(2*A2 + v*(3*A3 + v*(4*A4 + v*(5*A5))))


a_star = f(num('-0.81')) - U*b_star*num('-0.81').sin() - Q(b_star)
JOIN, SLOPE = num('-0.42'), num('1.18')
def line(v): return a_star + Q(JOIN) + SLOPE*(v - JOIN)
def poly(v): return a_star + Q(v)


top = U*num('0.806').sin()
claim('UpperNumericCertificate', 'line_slope_check', bool(-U*num('-0.81').sin() < SLOPE) and bool(SLOPE < U) and bool(top < SLOPE))


def slope_tip(v):
    m = mean_value(Qd, v)
    return top < m and m < U and mean_value(lambda y: 1 - poly(y) + (y - 1)*Qd(y), v) < num('-0.001')


ok, n = cover(slope_tip, JOIN, num('0.5'), 8)
claim('UpperNumericCertificate', 'poly_slope_tip_check', ok, f'{n} boxes')
claim('UpperNumericCertificate', 'line_tip_check', bool(1 - line(JOIN) + (JOIN - 1)*SLOPE < num('-0.001')))
ok, n = cover(lambda v: mean_value(lambda y: 2*(a_star + y*y*(A2 + y*y*A4)), v) < num('-0.0005'),
              arb(0), num('0.42'), 8)
claim('UpperNumericCertificate', 'even_check', ok, f'{n} boxes')
ok, n = cover(lambda v: mean_value(lambda y: 2*a_star + Q(JOIN) + Q(y) + SLOPE*(-y - JOIN), v)
              < num('-0.0005'), num('0.42'), num('0.5'), 8)
claim('UpperNumericCertificate', 'mixed_check', ok, f'{n} boxes')


def diff_t(v, c, g, m): return 1 + c*(v*m - g - c*m)


def diff_r(v, c, g, m):
    t, e = diff_t(v, c, g, m), 1 - c*v
    return t*t - (1 - c*c)*(e*e)*(U*U - m*m)


def price_boxes(price, slope, vs):
    cells, n = [(v, hull(arb(i)/8, arb(i + 1)/8)) for v in vs for i in range(8)], 0
    while cells:
        v, c = cells.pop()
        n += 1
        if n > 200000:
            return False, f'{n} boxes'
        if diff_t(v, c, price(v), slope(v)) < 0:
            continue
        dv, dc = Dual(v, [arb(1), arb(0)]), Dual(c, [arb(0), arb(1)])
        r = diff_r(dv, dc, price(dv), slope(dv))
        a, b = v.mid(), c.mid()
        wv, wc = r.g[0]*(v - a), r.g[1]*(c - b)
        if diff_r(a, b, price(a), slope(a)) + wv + wc < 0:
            continue
        if float(wv.rad()) > float(wc.rad()):
            cells += [(hull(v.lower(), a), c), (hull(a, v.upper()), c)]
        else:
            cells += [(v, hull(c.lower(), b)), (v, hull(b, c.upper()))]
    return True, f'{n} boxes'


claim('UpperNumericCertificate', 'poly_box_check', *price_boxes(poly, Qd, [hull(JOIN + num('0.115')*i, JOIN + num('0.115')*(i + 1))
                                                for i in range(8)]))
claim('UpperNumericCertificate', 'line_box_check', *price_boxes(line, lambda v: SLOPE, [JOIN]))
CLIP = num('-0.31')
claim('UpperNumericCertificate', 'small_y_check', bool(smooth_a(CLIP) + 2*U*(CLIP.sin() + 1) < 6))


def opening_b(w):
    si, c = w.sin()/w, (w/2).cos()
    return (1 - si*si)/(c*c)


def geom_jet(w, b):
    si = w.sin()/w
    sp = (w.cos() - si)/w
    spp = -si - 2*sp/w
    c, t = (w/2).cos(), (w/2).tan()
    a = 1/(c*c)
    bp = b*t - 2*a*si*sp
    return bp, 2*bp*t + b*(a/2 - t*t) - 2*a*(sp*sp + si*spp)


def ratio(y): return (1 - y)/(1 + y)
def opening_r(w): return (1 - opening_b(w)).sqrt()
def opening_y(w): return ratio(opening_r(w))


def outward_jet(w):
    r = opening_r(w)
    bp, bpp = geom_jet(w, opening_b(w))
    yp = bp/r/(1 + r)/(1 + r)
    return yp, yp*(bpp/bp + bp/(2*r)*(1/r + 2/(1 + r)))


def center_jet(r, u):
    bp, bpp = geom_jet(2*u, 1 - r*r)
    up = -r/bp
    return up, -(1 + 2*bpp*up*up)/bp


W0, W1 = num('1.45'), num('1.49')
rising, _ = cover(lambda w: geom_jet(w, opening_b(w))[0] > 0, W0, W1, 8)
assert rising


def center_u(r):
    level, w = 1 - r*r, num('1.47')
    for _ in range(8):
        w = (w - (opening_b(w) - level)/geom_jet(w, opening_b(w))[0]).mid()
    e = arb(10)**-40
    assert opening_b(w - e) < level and level < opening_b(w + e) and w - e > W0 and w + e < W1
    return arb(w, e)/2


def ajet(z):
    c, s, x = z.cos(), z.sin(), sol(-z)
    l = lambda_at(U, c, -s, x)
    return -U*c*(1 + l), U*(s*(1 + l) + c*lamd(c, -s, x, l))


def first_term(r, u, eta):
    up, upp = center_jet(r, u)
    zp = up + arb(eta)/2
    p1, p2 = ajet(u + eta*r/2)
    return 2*eta*p1*zp + (1 + eta*r)*(p2*zp*zp + p1*upp)


def halves(x): return [hull(x.lower(), x.mid()), hull(x.mid(), x.upper())]


edges = [arb(i)/(7*512) for i in range(513)]
levels = [center_u(e) for e in edges]
ok, n = True, 0
for i in range(512):
    cells = [(hull(edges[i], edges[i + 1]), hull(levels[i], levels[i + 1]))]
    r, u = cells[0]
    ok = ok and inside(u + r/2, '-0.31', '0.806') and inside(u - r/2, '-0.31', '0.806')
    while cells and ok:
        r, u = cells.pop()
        n += 1
        ok = n < 200000
        if not first_term(r, u, -1) + first_term(r, u, 1) < 0:
            cells += [(a, u) for a in halves(r)] if r.rad() > u.rad() else [(r, a) for a in halves(u)]
claim('UpperNumericCertificate', 'central_first_check', ok, f'512 slabs, {n} boxes')

edges = [arb(1)/7 + (arb(1)/5 - arb(1)/7)*i/32 for i in range(33)]
levels = [center_u(e) for e in edges]
half_pi = arb.pi()/2
ok = True
for i in range(32):
    r, u = hull(edges[i], edges[i + 1]), hull(levels[i], levels[i + 1])
    ok = ok and bool(abs(u + r/2) < half_pi) and inside(u - r/2, '-0.31', '0.806')
claim('UpperNumericCertificate', 'central_second_angle_check', ok, '32 slabs')


def poly_tree(i):
    pair = ('L', 'L')
    return 'L', ('L', ((pair if i == 31 else 'L'), (('L', pair) if i < 5 else pair)))


def analytic_tree(i): return ((((('L' if i == 31 else ('L', 'L')), 'L'), 'L'), 'L'), 'L'), 'L'


def leaves(tree, a, b):
    if tree == 'L':
        return [(a, b)]
    m = (a + b)/2
    return leaves(tree[0], a, m) + leaves(tree[1], m, b)


def slopes_poly(a, b):
    out, w = None, (b - a)/64
    for i in range(64):
        v = mean_value(Qd, hull(a + w*i, a + w*(i + 1)))
        out = v if out is None else out.union(v)
    return out


def largest(k, *ends):
    return max((k*e).upper() for e in ends)


boxes = 0


def second_box(i, lo, hi, lm, gm, slopes):
    global boxes
    a, b = edges[i], edges[i + 1]
    rm = (a + b)/2
    um = center_u(rm)
    whole_r, whole_u, visits = hull(a, b), hull(levels[i], levels[i + 1]), hull(lo, hi)
    am = smooth_a(um - rm/2)
    val = 1 + gm - U*(1 + lm)*(um + rm/2).sin() + ratio(rm)*am
    steep = ajet(whole_u - whole_r/2)[0]
    cells, tries = [(whole_r, whole_u)], 0
    while cells:
        s, u = cells.pop()
        tries += 1
        boxes += 1
        if tries > 4000:
            return False
        zp, up = u + s/2, center_jet(s, u)[0]
        amr = am + steep*((u - s/2) - (um - rm/2))
        dl = slopes - U*zp.sin()
        dr = (-U*(1 + visits)*zp.cos()*(up + arb(1)/2) + (-2/((1 + s)*(1 + s)))*amr
              + ratio(s)*ajet(u - s/2)[0]*(up - arb(1)/2))
        if not val + largest(dl, lo - lm, hi - lm) + largest(dr, a - rm, b - rm) < 0:
            cells += [(k, u) for k in halves(s)] if s.rad() > u.rad() else [(s, k) for k in halves(u)]
    return True


ok, count = True, 0
for i in range(32):
    lm = (-1 + JOIN)/2
    ok = second_box(i, arb(-1), JOIN, lm, line(lm), SLOPE) and ok
    count += 1
    for lo, hi in leaves(poly_tree(i), Fraction(-42, 100), Fraction(1, 2)):
        lo, hi, lm = num(lo), num(hi), num((lo + hi)/2)
        ok = second_box(i, lo, hi, lm, poly(lm), slopes_poly(lo, hi)) and ok
        count += 1
    for lo, hi in leaves(analytic_tree(i), Fraction(-81, 100), Fraction(31, 100)):
        lo, hi, th = num(lo), num(hi), num((lo + hi)/2)
        lm = lam(th)
        ok = second_box(i, lam(lo), lam(hi), lm, f(th) - U*lm*th.sin(),
                        hull(-U*hi.sin(), -U*lo.sin())) and ok
        count += 1
claim('UpperNumericCertificate', 'central_second_box_check', ok, f'{count} leaves, {boxes} boxes')
claim('UpperNumericCertificate', 'local_right_check', bool(lam(num('-0.2823')) < 1))

lam_p, home = lam(p), t_/s_


def local_cell(T, w):
    c, s, x = T.cos(), T.sin(), sol(T)
    l = lambda_at(U, c, s, x)
    y = opening_y(w)
    z = -q + 14*(l - lam_p) + 27*(y - home)
    if not inside(z, '-0.31', '0.806'):
        return False
    ngpp = U*c/lamd(c, s, x, l)
    yp, ypp = outward_jet(w)
    wy = 1/yp
    wyy, gap = -ypp*wy*wy*wy, w - z
    ap, app = ajet(z)
    cg, sg = gap.cos(), gap.sin()

    def entry(i, j):
        zi, zj = 14*i[0] + 27*i[1], 14*j[0] + 27*j[1]
        di, dj = wy*i[1] - zi, wy*j[1] - zj
        return (ngpp*i[0]*j[0] + U*cg*(i[0]*dj + j[0]*di) + U*(1 - l)*(sg*di*dj - cg*wyy*i[1]*j[1])
                + ap*(i[1]*zj + j[1]*zi) + y*app*zi*zj)
    aa, ab, bb = entry((1, 0), (1, 0)), entry((1, 0), (-2, 1)), entry((-2, 1), (-2, 1))
    return bool(aa < 0) and bool(aa*bb - ab*ab > 0)


phases = [num('-0.2855') + num('0.0032')*i/32 for i in range(33)]
angles = [num('0.6816') + num('0.0026')*i/32 for i in range(33)]
cells = [(hull(phases[i], phases[i + 1]), hull(angles[j], angles[j + 1])) for i in range(32) for j in range(32)]
n = 0
while cells and n < 100000:
    T, w = cells.pop()
    n += 1
    if not local_cell(T, w):
        cells += [(a, b) for a in halves(T) for b in halves(w)]
claim('UpperNumericCertificate', 'local_cell_check', not cells, f'1024 cells, {n} boxes')
claim('UpperNumericCertificate', 'outward_min_check', bool(opening_y(num('0.077')) < arb(1)/2000))
claim('UpperNumericCertificate', 'outward_max_check', bool(opening_y(num('1.4566')) > arb(2)/3))

source = (LEAN/'DelaunayStretch/NumericInterface/OutwardPlans.lean').read_text(encoding='utf-8')
trees = {m.group(1): re.findall(r'[lw]|-?\d+', m.group(2)) for m in
         re.finditer(r'def tree(\d{3}) : OutwardSplit := tree%\n((?:  [lw0-9 \-]+\n)+)', source)}
assert len(trees) == 14


def expand(tokens, a0, b0, c0, d0):
    out, pos = [], 0

    def rec(lo, hi, a, b):
        nonlocal pos
        k = tokens[pos]
        pos += 1
        if k == 'l':
            rec(lo, (lo + hi)/2, a, b)
            rec((lo + hi)/2, hi, a, b)
        elif k == 'w':
            rec(lo, hi, a, (a + b)/2)
            rec(lo, hi, (a + b)/2, b)
        else:
            out.append((lo, hi, a, b, int(k)))
    rec(a0, b0, c0, d0)
    assert pos == len(tokens)
    return out


memo = {}


def once(fun, x):
    key = fun.__name__, x
    if key not in memo:
        memo[key] = fun(num(x))
    return memo[key]


envelope_clip = smooth_a(CLIP)
stats = {}


def outward_box(kind, lo, hi, a, b, n):
    z = arb(fmpq(n, 100000000))
    if not (n <= 80600000 and abs(z) < half_pi):
        return False
    av = smooth_a(z) if n >= -31000000 else envelope_clip + 2*U*(CLIP.sin() - z.sin())
    mid = (lo + hi)/2
    if kind == 'analytic':
        l0, l1, lm, sm = once(lam, lo), once(lam, hi), once(lam, mid), num(mid).sin()
        gm, slopes = once(f, mid) - U*lm*sm, hull(-U*num(hi).sin(), -U*num(lo).sin())
    else:
        l0, l1, lm = num(lo), num(hi), num(mid)
        gm, slopes = (line(lm), SLOPE) if kind == 'line' else (poly(lm), slopes_poly(l0, l1))
    a, b, wm = num(a), num(b), num((a + b)/2)
    val = 1 - gm - U*(1 - lm)*(wm - z).sin() + opening_y(wm)*av
    v = hull(opening_b(a), opening_b(b))
    r = hull(opening_r(b), opening_r(a))
    visits, worst = hull(l0, l1), None
    cells, tries = [hull(a, b)], 0
    while cells:
        s = cells.pop()
        tries += 1
        if tries > 20000:
            return False
        steep = geom_jet(s, v)[0]/r/(1 + r)/(1 + r)
        dl = U*(s - z).sin() - slopes
        dw = steep*av - U*(1 - visits)*(s - z).cos()
        bound = val + largest(dl, l0 - lm, l1 - lm) + largest(dw, a - wm, b - wm)
        if bound < 0:
            worst = bound.upper() if worst is None else max(worst, bound.upper())
        else:
            cells += halves(s)
    st = stats.setdefault(kind, [0, 0, None])
    st[0] += 1
    st[1] += tries
    st[2] = worst if st[2] is None else max(st[2], worst)
    return True


fr = Fraction
openings = [(fr('0.077'), fr('0.6816')), (fr('0.6816'), fr('0.6842')), (fr('0.6842'), fr('1.4566'))]
rows = {'line': [('00', fr(-1), fr('-0.42'))], 'poly': [('10', fr('-0.42'), fr('0.5'))],
        'analytic': [('20', fr('-0.81'), fr('-0.2855')), ('21', fr('-0.2855'), fr('-0.2823')),
                     ('22', fr('-0.2823'), fr('0.31'))]}
assert '211' not in trees
for kind, parts in rows.items():
    ok = True
    for key, lo, hi in parts:
        for j, (a, b) in enumerate(openings):
            if key + str(j) in trees:
                for leaf in expand(trees[key + str(j)], lo, hi, a, b):
                    ok = outward_box(kind, *leaf) and ok
    st = stats[kind]
    claim('UpperNumericCertificate', f'outward_{kind}_check', ok, f'{st[0]} leaves, {st[1]} boxes, largest bound {float(st[2]):.2e}')


def along(test, a, b):
    def on(T): return bool(test(T, sol(T), T.cos(), T.sin()))
    ok, n = cover(on, a, b, 32)
    return ok, f'{n} boxes'


ball = arb(0, num('0.001'))
claim('LowerNumericCertificate', 'rail_control_check', *along(lambda T, x, c, s: x > 0 and x < num('0.9'), -D, p))
claim('LowerNumericCertificate', 'rail_G_check', *along(lambda T, x, c, s: G(U, c, s, x) > -1 and G(U, c, s, x) < 0, -D, p))
claim('LowerNumericCertificate', 'initial_angle_check', *along(lambda T, x, c, s: inside(x.asin() + T + ball, '0.27', '0.34')
                                    and inside(x.asin() - T + ball, '0.87', '1.82'), -D, p))
claim('LowerNumericCertificate', 'repeat_angle_check', *along(lambda T, x, c, s: inside(x.asin() + T + ball, '0.27', '0.34')
                                   and inside(x.asin() - T + ball, '0.87', '1.10'), q, p))
ini, = flow(U, -D, sigma0, [p], rails=True)
rep, = flow(U, q, at_q, [p], rails=True)
assert ini[0].overlaps(at_p) and rep[0].overlaps(at_p)
eps9 = arb(0, num('0.0000000024'))


def short(r): return r[1] - 1 + r[0]
def long_(r): return r[1] + 1 - r[0]
def long_x(r, l, b): return r[2] + r[0]*b.sin() - l.sin()
def long_y(r, l, b): return r[3] - r[0]*b.cos() + l.cos()


ini, rep = ini[1], rep[1]
claim('LowerNumericCertificate', 'initial_short_length_check', inside(D*short(ini) + eps9, '0.175', '0.177'))
claim('LowerNumericCertificate', 'initial_long_length_check', inside(D*long_(ini) + eps9, 0, '0.89'))
claim('LowerNumericCertificate', 'initial_long_x_check', inside(D*long_x(ini, -D, p) + eps9, '0.830', '0.831'))
claim('LowerNumericCertificate', 'initial_switch_radius_check', inside(D*(ini[0]/s_), '0.590', '0.593'))
claim('LowerNumericCertificate', 'initial_next_width_check', inside(D*(ini[0]*t_/s_), 0, '0.018'))
claim('LowerNumericCertificate', 'repeat_short_length_check', bool(short(rep) + eps9 > num('0.0435')))
claim('LowerNumericCertificate', 'repeat_long_length_check', inside(long_(rep) + eps9, 0, '0.395'))
claim('LowerNumericCertificate', 'repeat_long_projection_check', bool((long_x(rep, q, p) + eps9)*num('0.15').sin()
                                           + (long_y(rep, q, p) + eps9)*num('0.15').cos() > num('0.263')))
claim('LowerNumericCertificate', 'repeat_switch_radius_check', inside(rep[0]/s_, '1.260', '1.263'))
claim('LowerNumericCertificate', 'repeat_next_width_check', inside(rep[0]*t_/s_, 0, '0.0372'))
claim('LowerNumericCertificate', 'query_margin_check', *along(lambda T, x, c, s: c - abs(-Fx(U, c, s, x)/U) > num('0.05'), -D, p))
cq, sq = q.cos(), q.sin()
height = -Fx(U, cq, sq, at_q)/U
claim('LowerNumericCertificate', 'restart_height_check', bool(height > num('0.8141')) and bool(height < num('0.8169')))
def terminal_t(a): return ((q + a).sin() - d(a)*sq)/a


z = height + arb(0, arb(3)/1250000000)
claim('LowerNumericCertificate', 'terminal_trial_check', bool(z < terminal_t(num('0.712665'))) and bool(terminal_t(num('0.712667')) < z))
V, a = hull(num('1.59349860184618'), num('1.59349860184619')), hull(num('0.712665'), num('0.712667'))
rest = a.asin()/a - fval(V, cq, sq, at_q) - V*(((q + a).cos() - d(a)*cq)/a)
claim('LowerNumericCertificate', 'terminal_residual_check', bool(rest > arb(-3)/1000) and bool(rest < arb(-1)/400))

for name in HYPOTHESES:
    ok, note = results.get(name, (False, 'no check'))
    print(f'{"proved" if ok else "NOT PROVED"}  {name:52s} {note}'.rstrip())
good = sum(results.get(name, (False,))[0] for name in HYPOTHESES)
print(f'{"PASS" if good == len(HYPOTHESES) else "FAIL"} {good} of {len(HYPOTHESES)} hypotheses proved')
sys.exit(good != len(HYPOTHESES))
