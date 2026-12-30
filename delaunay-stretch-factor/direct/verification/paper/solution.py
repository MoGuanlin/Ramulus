"""Enclosures for the solution V of the differential equation of Section 4 and for the angle beta.

Every number is a ball of the Arb library (python-flint) that contains the exact value. A comparison
is true only if it holds for the whole ball. With k = cos(beta) the functions satisfy

    V  = (1-k)/(2 k^3) (C (k cos r - (1+k) cos(r+beta)) - 1 - k + k^2),
    V' = sin(beta)/(2 k^3 (1+k)) (C (k cos r - (1+k+k^2) cos(r+beta)) - 1 - k),
    V''= 1/(2 k^3) (C (k cos r - (1+k^2) cos(r+beta)) - 1),
    beta' = k (1 + C ((1-k) cos r + cos(r+beta))) / (3 - 2 k^2 - C (k (3-k) cos r - 3 cos(r+beta))).

The first equation says that the expression in the differential equation is stationary at beta. The
last one is an analytic differential equation for beta. It is solved with Taylor polynomials.
"""
from math import floor

from flint import acb, arb, arb_series, ctx, fmpq

ctx.prec = 128
N = 28                       # degree of the Taylor polynomials
LOW = 4                      # degree of the shorter polynomials that the covers use
RATE = 1024
STEP = arb(1)/RATE           # length of a step
SLACK = arb(2)**-20          # each step is valid a little beyond its ends
PI = arb.pi()


def num(p, q=1): return arb(fmpq(p, q))
def dec(s): return arb(fmpq(int(s.replace('.', '')), 10**len(s.split('.')[1])))
def hull(a, b): return arb(a).union(arb(b))
def halves(x): return [hull(x.lower(), x.mid()), hull(x.mid(), x.upper())]


def pieces(a, b, n):
    a, b = arb(a), arb(b)
    return [hull(a + (b - a)*i/n, a + (b - a)*(i + 1)/n) for i in range(n)]


# the solution a0 of cos a = a; cos x - x is decreasing
_a = arb('0.73908513321516064165531208767387340401341')
_e = arb(10)**-36
assert (_a - _e).cos() > _a - _e and (_a + _e).cos() < _a + _e
A0 = arb(_a.mid(), _e)
T = PI/2 - A0
F = PI - T
END = num(204, 100)

I = hull(dec('1.59349860'), dec('1.59349861'))
C_LO, C_HI = dec('1.593498601845181'), dec('1.593498601847181')


def closed(C, r, j):
    """beta', V, V', V'' at r if beta(r) = j."""
    k, cr, cx = j.cos(), r.cos(), (r + j).cos()
    g = 1/(2*k*k*k)
    return (k*(1 + C*((1 - k)*cr + cx))/(3 - 2*k*k - C*(k*(3 - k)*cr - 3*cx)),
            (1 - k)*g*(C*(k*cr - (1 + k)*cx) - 1 - k + k*k),
            j.sin()/(1 + k)*g*(C*(k*cr - (1 + k + k*k)*cx) - 1 - k),
            g*(C*(k*cr - (1 + k*k)*cx) - 1))


def slope(C, r, j):
    """beta', its derivative with respect to beta, and X, where beta' = -Z/X, on balls r and j
    (real or complex), as mean value forms."""
    def zx(r, j):
        k, cr, cx = j.cos(), r.cos(), (r + j).cos()
        return k*(1 + C*((1 - k)*cr + cx)), C*(k*(3 - k)*cr - 3*cx) - 3 + 2*k*k
    r0, j0 = r.mid(), j.mid()
    dr, dj = r - r0, j - j0
    Z0, X0 = zx(r0, j0)
    x = r + j
    k, s, cr, sr, cx, sx = j.cos(), j.sin(), r.cos(), r.sin(), x.cos(), x.sin()
    Zr, Zj = -k*C*((1 - k)*sr + sx), k*C*(s*cr - sx) - s*(1 + C*((1 - k)*cr + cx))
    Xr, Xj = C*(3*sx - k*(3 - k)*sr), C*(3*sx - s*(3 - 2*k)*cr) - 4*k*s
    Z, X = Z0 + Zr*dr + Zj*dj, X0 + Xr*dr + Xj*dj
    fr, fj = (Z*Xr - Zr*X)/(X*X), (Z*Xj - Zj*X)/(X*X)
    return -Z0/X0 + fr*dr + fj*dj, fj, X


def horner(co, u):
    r = co[-1]
    for a in reversed(co[:-1]):
        r = r*u + a
    return r


def partials(C, r, b):
    """(Q, dQ/dbeta, dQ/dC) at fixed r for Q = beta', V, V', V'' on the balls C, r, b."""
    ctx.cap = 2
    u = closed(C, arb_series([r]), arb_series([b, 1]))
    v = closed(arb_series([C, 1]), arb_series([r]), arb_series([b]))
    return [(p[0], p[1], q[1]) for p, q in zip(u, v)]


def disk(x, rad): return acb(x + arb(0, rad), arb(0, rad))


class Step:
    """The solutions for all C in C0 + dC on r + span. At r the angle beta for C0 lies in b0, and the
    derivative of V(r) with respect to C lies in VC.

    For beta, beta', V, V', V'' it stores a polynomial of degree N whose constant term is a ball. This
    ball contains the constant term of the Taylor polynomial at r of the solution for C0 through
    mid(b0), a bound for the rest of the Taylor series, and the deviation of the other solutions. The
    rest of the series is bounded with Cauchy's estimate. On the complex disc |z - r| <= rho the
    solution exists and stays in |w - b0| <= rad, because rho sup|beta'| <= rad there."""

    def __init__(self, C0, dC, r, b0, VC, span, end):
        C, mid = C0 + dC, arb(b0.mid())
        # beta(r) for all C: d beta/dC = (VC - W_C)/W_beta, where V = W(C, r, beta)
        at = partials(C0, r, b0)[1]
        B = (VC - at[2])/at[1]
        for _ in range(20):
            box = b0 + B*dC
            q = partials(C, r, box)[1]
            new = (VC - q[2])/q[1]
            if B.contains(new):
                break
            B = arb(new.mid(), new.rad()*2 + arb(2)**-60)
        else:
            raise ArithmeticError('no enclosure at the start of the step')
        # complex disc
        for q in (64, 80, 96, 128, 160, 192, 256, 320):
            rho = arb(1)/q
            rad = rho*arb(1.5)*abs(closed(C0, r, mid)[0]).upper() + arb(2)**-9
            z, w = disk(r, rho), disk(box, rad)
            val = slope(acb(C), z, w)[0]
            if val.is_finite() and abs(val).upper()*rho < rad:
                break
        else:
            raise ArithmeticError('no complex disc')
        val = [val] + list(closed(acb(C), z, w)[1:])
        q = (abs(span).upper()/rho).upper()
        rest = q**(N + 1)/(1 - q)
        rest = [arb(0, (rad*rest).upper())] + [arb(0, (abs(v).upper()*rest).upper()) for v in val]
        # an interval for beta on the whole step and all C
        rs, tube = r + span, box
        for _ in range(60):
            image = box + span*slope(C, rs, tube)[0]
            if not image.is_finite():
                raise ArithmeticError('no enclosure')
            if tube.contains(image):
                break
            tube = arb(image.mid(), image.rad()*arb(1.1) + arb(2)**-90)
        else:
            raise ArithmeticError('no enclosure on the step')
        tube = image
        S = partials(C, rs, tube)
        g = 1/tube.sin()                                   # the derivative of V' with respect to V, so
        k = tube.cos()                                     # (V')_C = g V_C - w
        w = tube.sin()/(2*k*(1 + k))*(rs + tube).cos()
        grow = lambda u: (u*g).exp()
        Vs = grow(span)*VC - span*grow(span)*w             # V_C on the whole step
        off = at[1]*(b0 - mid)                             # deviation of V(r) for C0
        offs = grow(span)*off
        # Taylor polynomials
        co = [mid]
        for i in range(1, N + 1):
            ctx.cap = i
            co.append(closed(C0, arb_series([r, 1]), arb_series(co))[0][i - 1]/i)
        ctx.cap = N + 1
        near = arb_series(co)
        P = [[p[i] for i in range(N + 1)] for p in (near, *closed(C0, arb_series([r, 1]), near))]
        v_end = horner(P[2], end) + rest[2] + grow(end)*off
        self.r, self.span, self.tube = r, span, tube
        fb, X = slope(C, rs, tube)[1:]
        Wb, Wc = tube.sin()*X/(2*k**4), S[1][2]
        dev = [offs/Wb, (Vs - Wc)/Wb]                      # deviation of beta per V(r) and per C
        self.dV, self.dV1 = Vs, Vs*g - w
        P[0][0] += rest[0] + dev[0] + dev[1]*dC
        P[1][0] += rest[1] + fb*dev[0] + (S[0][2] + fb*dev[1])*dC
        P[2][0] += rest[2] + offs + Vs*dC
        P[3][0] += rest[3] + offs*g + self.dV1*dC
        P[4][0] += rest[4] + S[3][1]*dev[0] + (S[3][2] + S[3][1]*dev[1])*dC
        h = abs(span).upper()
        self.p = P
        self.low = [p[:LOW] + [p[LOW] + arb(0, sum(abs(a).upper()*h**(i + 1) for i, a in
                    enumerate(p[LOW + 1:])).upper())] for p in P]
        # beta at the end of the step for C0, from V = W(C0, r, beta)
        x = arb(horner([mid] + P[0][1:], end).mid())
        e = r + end
        y = partials(C0, e, hull(x - arb(2)**-20, x + arb(2)**-20))[1][1]
        self.next = x + (v_end - closed(C0, e, x)[1])/y
        assert abs(self.next - x) < arb(2)**-21
        self.VC = grow(end)*VC - end*grow(hull(0, end))*w


class Solution:
    """beta, beta', V, V', V'' for every C in a ball, on an interval that contains [T, 2.04]."""

    def __init__(self, C, lo=num(815, 1000), hi=num(2045, 1000)):
        self.C = C
        C0 = arb(C.mid())
        dC = C - C0
        b0 = self.start(C0)                                        # V(T) = C cos T - 1
        self.steps = {}
        for sign, stop in ((1, hi), (-1, lo)):
            span = hull(-SLACK, STEP + SLACK) if sign > 0 else hull(-STEP - SLACK, SLACK)
            k, b, VC = 0, b0, T.cos()
            while not (T + k*STEP > stop if sign > 0 else T + k*STEP < stop):
                st = Step(C0, dC, T + k*STEP, b, VC, span, sign*STEP)
                self.steps[k if sign > 0 else k - 1] = st
                b, VC, k = st.next, st.VC, k + sign
        self.lo, self.hi = min(self.steps), max(self.steps)
        self.b = self.steps[0].p[0][0]                             # beta(T)

    @staticmethod
    def start(C):
        """An interval that contains the angle j with W(C, T, j) = C cos T - 1."""
        v, x = C*T.cos() - 1, arb('1.0692496')
        for _ in range(8):
            ctx.cap = 2
            y = closed(C, arb_series([T]), arb_series([x, 1]))[1] - v
            x = arb((x - y[0]/y[1]).mid())
        for e in range(116, 6, -1):
            d = arb(2)**-e
            if closed(C, T, x - d)[1] - v < 0 and closed(C, T, x + d)[1] - v > 0:
                return arb(x, d)
        raise ArithmeticError('no start')

    def cells(self, x):
        a, b = x.lower(), x.upper()
        i, j = (floor(float(e - T)*RATE) for e in (a, b))
        if i < self.lo or j > self.hi:
            raise ValueError('outside of the interval')
        for k in range(i, j + 1):
            st = self.steps[k]
            u = hull(a if k == i else T + k*STEP, b if k == j else T + (k + 1)*STEP) - st.r
            assert st.span.contains(u)
            yield st, u

    def __call__(self, x, kinds=(0, 1, 2, 3, 4)):
        """Enclosures on the ball x of the chosen functions: 0 beta, 1 beta', 2 V, 3 V', 4 V''."""
        out = None
        for st, u in self.cells(x):
            val = [horner(st.p[m], u) for m in kinds]
            out = val if out is None else [p.union(q) for p, q in zip(out, val)]
        return out

    def by_C(self, x):
        """The derivatives of V and V' with respect to C on the ball x."""
        out = None
        for st, u in self.cells(x):
            val = [st.dV, st.dV1]
            out = val if out is None else [p.union(q) for p, q in zip(out, val)]
        return out
