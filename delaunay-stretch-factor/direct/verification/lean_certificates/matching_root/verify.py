"""Closed-domain matching-root and gap-cover certificate.
Run with: python3 -B verify.py
"""
from pathlib import Path
from flint import arb as R, arb_series as S, ctx

HERE = Path(__file__).resolve().parent
ctx.prec = 192
ORDER = 10
ctx.cap = ORDER + 1
PI = R.pi()
P = PI / 2
UNIT = R(0, 1)
ONE = R(1)
I = R('1.59349860').union(R('1.59349861'))
CENTER = (R('1.593498601846181'), R('1.286888702249847'), R('1.171809061943378'))
BOX = (I, R('1.28688').union(R('1.28690')), R('1.17180').union(R('1.17182')))
N = 2000
LEFT, RIGHT, SPLIT = 1640, 2700, 1663


def check(condition, *why):
    if not condition:
        raise ArithmeticError(why)


def between(a, lo, hi, name='range'):
    check(a.is_finite() and R(lo) < a and a < R(hi), name, a, lo, hi)


def initial():
    a = R(73908513321516064165531208767387340401341175890075) / 10**50
    b = a + ONE / 10**50
    check(a.cos() > a and b.cos() < b, 'fan zero')
    r0 = P - a.union(b)
    between(r0, '.8317', '.8318')
    check(R(SPLIT)/N < r0 < R(SPLIT+1)/N)
    check(100*LEFT == 82*N and 100*RIGHT == 135*N)
    check(PI > R('3.14159') and PI < R('3.14160'))
    check(R('.82').sin() > R('.70') and R('.75').cos() > R('.70'))
    check(R('1.4').sin() > R('.9'))
    return r0


def grad(A, B, w, p):
    q = 1-p*p
    return A/2 + p*(3*p-2*B-p*p*p)/(q*q) + w*q/(2*p*p)


def curvature(B, w, p):
    q = 1-p*p
    return 2*((B-1)*(1+3*p*p)+(1-p)**3)/(q*q*q) + w/(p*p*p)


def isolate(A, B, w):
    check(w > 0 and B > 1, 'objective', B, w)
    left, right = R('.24'), R('.64')
    check(grad(A, B, w, left) > 0 and grad(A, B, w, right) < 0,
          'stationarity bracket', A, B, w)
    for _ in range(4):
        m = (left+right)/2
        val = grad(A, B, w, m)
        if val > 0:
            left = m
        elif val < 0:
            right = m
        else:
            left, right = m-R('.005'), m+R('.005')
            check(grad(A, B, w, left) > 0 and grad(A, B, w, right) < 0)
            break
    p = left.union(right)
    for _ in range(10):
        between(p, '.2', '.7', 'Newton domain')
        m = p.mid()
        den = curvature(B, w, p)
        check(den > 0, 'curvature', den)
        p = p.intersection(m + grad(A, B, w, m)/den)
    between(p, '.2', '.7', 'optimizer')
    return p


def rates(co, si, C, w, p, U):
    q = 1-p*p
    v = (1+p*p)/(2*p)
    return (v*w-(1+C*co)*p/2+p*p*(C*si-p)/q,
            v*U-co*p/2+si*p*p/q)


def profile(C, r, w, U, signs=False):
    si, co = r.sin_cos()
    B, H = C*si, C*co
    p = isolate(1+H, B, w)
    f, g = rates(co, si, C, w, p, U)
    q = 1-p*p
    v = (1+p*p)/(2*p)
    f2 = v*f + B*p/2 + H*p*p/q
    t = 2*p.atan()
    if signs:
        a = -B/2 - 2*H*p/(q*q) + q*f/(2*p*p)
        dp = a / curvature(B, w, p)
        f3 = v*f2 + H*p/2 - B*p*p/q - a*dp
        dt = 2*dp/(1+p*p)
        between(w, '.010', '.100', 'V')
        between(f, '-.25', '-.04', 'V prime')
        between(f2, '0', '1', 'V second')
        between(f3, '-10', '0', 'V third')
        between(t, '.53', '1.10', 'angle')
        check(dt < 0 and 1+q/(1+p*p)*dt > R('.20'), 'trial derivative', r, dt, p)
        between(r+t, '1.84', '1.92', 'sum')
        check(abs(g) < 8 and abs(U) < 2, 'sensitivity')
    return w, f, f2, U, g, t, p


def jets(C, r, w, U, p, order):
    # Coefficient i means derivative i divided by i factorial.
    si, co = S([r, ONE], order+1).sin_cos()
    A, B = 1+C*co, C*si
    den = curvature(B[0], w, p)
    check(den > 0)
    W, Y, Z = (S([a], order+1) for a in (w, U, p))
    for i in range(1, order+1):
        f, g = rates(co, si, C, W, Z, Y)
        check(f.prec >= i and g.prec >= i)
        W[i], Y[i] = f[i-1]/i, g[i-1]/i
        if i < order:
            residual = grad(A, B, W, Z)
            check(residual.prec > i)
            Z[i] = residual[i]/den
    return [W[i] for i in range(order+1)], [Y[i] for i in range(order+1)]


def evaluate(coeffs, x):
    v = coeffs[-1]
    for a in reversed(coeffs[:-1]):
        v = a + x*v
    return v


def step(C, r, w, U, end):
    # Tube size is based on the full grid spacing, also for shortened steps.
    h = end-r
    check(abs(h) < R('1.001')/N)
    domain = r.union(end)
    W, Y = w+UNIT/(3*N), U+10*UNIT/N
    full = profile(C, domain, W, Y, True)
    start = profile(C, r, w, U)
    top = jets(C, domain, W, Y, full[-1], ORDER)
    low = jets(C, r, w, U, start[-1], ORDER-1)
    parts = [a+[b[-1]] for a, b in zip(low, top)]
    return tuple(evaluate(a, h) for a in parts), (r, parts, full)


class Grid:
    def __init__(self, C):
        self.C, self.r0 = C, initial()
        self.pieces = {}
        self.knots = {}
        for direction, first, stop in ((1, SPLIT+1, RIGHT), (-1, SPLIT, LEFT)):
            r = self.r0
            w, U = C*r.cos()-1, r.cos()
            for i in range(first, stop+direction, direction):
                end = R(i)/N
                (w, U), piece = step(C, r, w, U, end)
                key = min(i, i-direction)
                self.pieces.setdefault(key, []).append(piece)
                self.knots[i] = (w, U)
                r = end
        check(sorted(self.pieces) == list(range(LEFT, RIGHT)))
        check(len(self.pieces[SPLIT]) == 2)
        print('grid', len(self.knots), 'knots, last V,U', *self.knots[RIGHT], flush=True)


def reversal(b):
    # Smooth formulas also used just outside the clipped comparison domain.
    between(b, '.43', '1.06', 'turn for extension')
    def angle(x):
        return (x/(2*(x/2).cos())).asin()-x/2
    r = angle(b.lower()).union(angle(b.upper()))
    t = b+r
    between(r, '0', '.25', 'exit')
    between(t, '0', '1.4', 'entrance')
    sr, cr = r.sin_cos()
    st, ct = t.sin_cos()
    den = ct+cr
    check(den > 0 and st > 0)
    rp = (1-ct)/den
    tp = 1+rp
    rpp = (st*tp*tp+sr*rp*rp)/den
    d = sr/st
    dp = (cr*rp-d*ct*tp)/st
    dpp = (cr*rpp-sr*rp*rp-2*dp*ct*tp-d*(ct*rpp-st*tp*tp))/st
    return d, dp, dpp, t, r


def at_match(grid, r, key):
    check(key > SPLIT and R(key)/N < r < R(key+1)/N)
    start, parts, _ = grid.pieces[key][0]
    w, U = (evaluate(a, r-start) for a in parts)
    return profile(grid.C, r, w, U)


def system(grid, xyz):
    C, x, y = xyz
    check(C is grid.C)
    v, f, f2, u, du, bx, _ = at_match(grid, x, 2573)
    w, g, g2, z, dz, by, _ = at_match(grid, y, 2343)
    si, co = y.sin_cos()
    d, dp, dpp, t, r = reversal(PI-x-y)
    G, Gp, Gpp = 1-C*co+w, C*si+g, C*co+g2
    Gc, Gpc = z-co, si+dz
    A, B, D = f2-dpp*G, dp*Gp-dpp*G, 2*dp*Gp-dpp*G-d*Gpp
    F = [v-d*G, f+dp*G, dp*G-d*Gp]
    jac = [[u-d*Gc, F[1], F[2]], [du+dp*Gc, A, B], [dp*Gc-d*Gpc, B, D]]
    return F, jac, (bx, by, d, t, r)


RHO = ONE/10**12
# Exact edges of a rectangle about the root, used both for the Hessian
# enclosure and to accept entire dyadic squares in cover().
XL, XH, YL, YH = (R(s) for s in ('1.2867','1.28699','1.17165','1.17197'))


def match(broad, thin):
    F, _, _ = system(thin, CENTER)
    _, jac, endpoints = system(broad, BOX)
    bx, by, d, t, r = endpoints
    b0 = profile(I, broad.r0, I*broad.r0.cos()-1, broad.r0.cos())[5]
    between(b0, '1.0692', '1.0693')
    between(bx, '.5957', '.5959')
    between(by, '.6882', '.6884')
    between(d, '.0448', '.045')
    between(t, '.7121', '.7124')
    between(r, '.0293', '.0295')
    check(PI-BOX[1]-BOX[2] < R('.684'))
    # Rational preconditioner. No numerical inverse is trusted.
    Y = [[R(a)/10**6 for a in row] for row in
         [[756396, 0, 0], [-425394641, 217638867, -56605464],
          [110681734, -56605464, 18993282]]]
    def dot(a, b):
        return sum(x*y for x, y in zip(a, b))
    for i, row in enumerate(Y):
        error = [int(i == j)-dot(row, column) for j, column in enumerate(zip(*jac))]
        check(sum(abs(a) for a in error) < ONE/5, 'norm', error)
        check(abs(dot(row, F)) < RHO/10, 'center displacement', dot(row, F))
    for a, lo, hi in zip(CENTER, ('1.59349860','1.28688','1.17180'),
                        ('1.59349861','1.28690','1.17182')):
        between(a + RHO*UNIT, lo, hi)
    check(XL < BOX[1] < XH and YL < BOX[2] < YH)
    _, H, _ = system(broad, (I, XL.union(XH), YL.union(YH)))
    A, B, D = H[1][1]-ONE/5000, H[1][2], H[2][2]-ONE/5000
    check(A > 0 and A*D-B*B > 0, 'local Hessian', A, B, D)
    print('match contraction and local Hessian passed', flush=True)


def derivative_bounds():
    check(R('1.35').cos() > R('.2') and PI-2*R('1.35') > R('.44'))
    for i in range(440, 1050):
        d, dp, dpp, t, r = reversal(R(i).union(R(i+1))/1000)
        check(0 < d < ONE/5 and abs(dp) < ONE/2 and abs(dpp) < 2,
              'extension derivatives', i)
    check(reversal(ONE)[-1] < R('.2'))


def cover(thin):
    cache = {}
    count = [0, 0, 0, 0, 0]

    def midpoint(i, m):
        if (i, m) not in cache:
            # Exact rational z = .82 + .53*(2*i+1)/(2*m).
            z = R(164*m + 53*(2*i+1))/(200*m)
            k = LEFT + 530*(2*i+1)//m
            check(LEFT <= k < RIGHT)
            if k == SPLIT:
                check(z > thin.r0 or z < thin.r0, 'direction')
                index = 0 if z > thin.r0 else 1
            else:
                index = 0
            start, parts, _ = thin.pieces[k][index]
            w, U = (evaluate(a, z-start) for a in parts)
            _, f, *_ = profile(thin.C, z, w, U)
            si, co = z.sin_cos()
            cache[i, m] = z, w, f, 1-thin.C*co+w, thin.C*si+f
        return cache[i, m]

    def visit(i, j, m):
        count[0] += 1
        check(m <= 2**28 and count[0] <= 2_000_000, 'subdivision limit', i, j, m)
        h = R(53)/(200*m)
        x, v, f, _, _ = midpoint(i, m)
        y, _, _, G, Gp = midpoint(j, m)
        b = PI-x-y
        if b-2*h > 1:
            count[1] += 1
            return
        if XL < x-h and x+h < XH and YL < y-h and y+h < YH:
            count[2] += 1
            return
        if b+2*h < R('1.05'):
            d, dp, _, _, _ = reversal(b)
            low = v-d*G - h*(abs(f+dp*G)+abs(dp*G-d*Gp)) - 7*h*h - 3*RHO
            dx, dy = abs(x-CENTER[1])+h+RHO, abs(y-CENTER[2])+h+RHO
            if low > (dx*dx+dy*dy)/10000:
                count[3] += 1
                return
        count[4] += 1
        for a in (0, 1):
            for b_index in (0, 1):
                visit(2*i+a, 2*j+b_index, 2*m)

    visit(0, 0, 1)
    check(count[0] == sum(count[1:]) == 4*count[4]+1)
    print('gap visits, outside, Hessian, Taylor, split', *count, flush=True)


def main():
    derivative_bounds()
    broad, thin = Grid(I), Grid(CENTER[0])
    match(broad, thin)
    cover(thin)
    print(HERE.name, 'certificate passed.')


if __name__ == '__main__':
    main()
