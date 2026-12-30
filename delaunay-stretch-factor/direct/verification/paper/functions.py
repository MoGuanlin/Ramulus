"""The functions of Sections 4 to 6 on balls, with first derivatives, and the subdivision of boxes.

Du is a value with partial derivatives. For a function f on a box the program uses two enclosures,
f(box) and f(m) + sum f_i(box) (x_i - m_i) with the midpoint m. At a corner of the graph (V at T and F,
d at r_1) the ball for the derivative contains the slopes on both sides, so that the second enclosure
stays valid."""
import math

from solution import *

ZERO, ONE = arb(0), arb(1)


class Du:
    __slots__ = ('v', 'd')

    def __init__(self, v, d): self.v, self.d = v, d

    def __add__(self, o):
        if isinstance(o, Du):
            return Du(self.v + o.v, [a + b for a, b in zip(self.d, o.d)])
        return Du(self.v + o, self.d)
    __radd__ = __add__

    def __neg__(self): return Du(-self.v, [-a for a in self.d])

    def __sub__(self, o):
        if isinstance(o, Du):
            return Du(self.v - o.v, [a - b for a, b in zip(self.d, o.d)])
        return Du(self.v - o, self.d)

    def __rsub__(self, o): return Du(o - self.v, [-a for a in self.d])

    def __mul__(self, o):
        if isinstance(o, Du):
            return Du(self.v*o.v, [a*o.v + self.v*b for a, b in zip(self.d, o.d)])
        return Du(self.v*o, [a*o for a in self.d])
    __rmul__ = __mul__

    def __truediv__(self, o):
        if isinstance(o, Du):
            q = self.v/o.v
            return Du(q, [(a - q*b)/o.v for a, b in zip(self.d, o.d)])
        return Du(self.v/o, [a/o for a in self.d])

    def chain(self, v, s): return Du(v, [s*a for a in self.d])
    def sin(self): return self.chain(self.v.sin(), self.v.cos())
    def cos(self): return self.chain(self.v.cos(), -self.v.sin())
    def sq(self): return self.chain(sq(self.v), 2*self.v)


def sq(x):
    if isinstance(x, Du):
        return x.sq()
    lo, up = x.abs_lower(), x.abs_upper()        # bounds of |x|; lo = 0 if the ball contains 0
    return hull(lo*lo, up*up)


def sin(x): return x.sin()
def cos(x): return x.cos()


def apply(x, fun):
    """fun(ball, want_slope) gives (value, slope or None)."""
    if isinstance(x, Du):
        v, s = fun(x.v, True)
        return x.chain(v, s)
    return fun(x, False)[0]


# -- the function eta(s) --------------------------------------------------------------------------
ETA_MAX = num(9, 10)
SPAN = hull(1 + ETA_MAX.cos(), 2)         # the derivative of x + sin x on [0, 0.9]


def eta(x):
    """The solution of eta + sin eta = x - sin x for x in [0, F]."""
    def at(p):                                             # p exact; a ball may reach a little below 0
        if p <= 0:
            return ZERO
        y = p - p.sin()
        g = float(y)
        d = g/2
        for _ in range(30):
            e = (d + math.sin(d) - g)/(1 + math.cos(d))
            d -= e
            if abs(e) < 1e-16:
                break
        d = arb(max(d, 0.))
        assert 0 <= d < ETA_MAX and y < ETA_MAX + ETA_MAX.sin()
        return d + (y - d - d.sin())/SPAN

    def f(y, s):
        d = at(arb(y.mid())) if y.rad() == 0 else hull(at(arb(y.lower())), at(arb(y.upper())))
        return d, (1 - y.cos())/(1 + d.cos()) if s else None
    return apply(x, f)


SMALL = num(2, 100)


def kappa(s):
    """sin eta(s)/sin s. For small s it uses 2 sin eta <= eta + sin eta = s - sin s."""
    if isinstance(s, Du):
        return sin(eta(s))/sin(s)
    if s > SMALL:
        return eta(s).sin()/s.sin()
    top = s.upper()
    return hull(0, (top/top.sin() - 1)/2) if top > 0 else ZERO


# -- the polynomial of Section 5 --------------------------------------------------------------------
P00, P01, P02 = dec('-0.34577168'), dec('-1.57622784'), dec('0.56819470')
P10, P11, P12 = dec('0.24447666'), dec('0.15554036'), dec('0.17220560')


def poly(p, a):
    q = p/(PI/2) - 1
    r = 2*sq(q) - 1
    return (P00 + P01*q + P02*r)*a + (P10 + P11*q + P12*r)*a*(4*sq(a) - 3)


def poly_phi(p, a):
    q = p/(PI/2) - 1
    return ((P01 + 4*P02*q)/(PI/2) + (P11 + 4*P12*q)/(PI/2)*(4*sq(a) - 3))*a


def poly_a(p, a):
    q = p/(PI/2) - 1
    r = 2*sq(q) - 1
    return (P00 + P01*q + P02*r) + (P10 + P11*q + P12*r)*(12*sq(a) - 3)


# -- V and the functions made from it ------------------------------------------------------------------
class Functions:
    def __init__(self, sol):
        self.sol, self.C = sol, sol.C
        self.base = sol.lo
        self.tab = []                                       # unions of 2^e consecutive steps
        for m in range(5):
            row = [horner(sol.steps[k].low[m], hull(0, STEP) if k >= 0 else hull(-STEP, 0))
                   for k in range(sol.lo, sol.hi + 1)]
            lev = [row]
            while len(lev[-1]) > 1:
                n, w = lev[-1], 1 << (len(lev) - 1)
                if len(n) <= w:
                    break
                lev.append([n[i].union(n[i + w]) for i in range(len(n) - w)])
            self.tab.append(lev)
        self.Tf = float(T.mid())
        self.b = sol.b
        # R with V'(R) = 0 and r1 with beta(r1) = T: a change of sign and one Newton step
        lo, hi = dec('1.8740123'), dec('1.87401231')
        assert self.ev(lo, 3) < 0 and self.ev(hi, 3) > 0
        x = hull(lo, hi)
        self.R = arb(x.mid()) - self.ev(arb(x.mid()), 3)/self.ev(x, 4)
        assert x.contains(self.R)
        lo, hi = dec('1.0190417'), dec('1.0190424')
        assert self.ev(lo, 0) > T and self.ev(hi, 0) < T
        x = hull(lo, hi)
        self.r1 = arb(x.mid()) - (self.ev(arb(x.mid()), 0) - T)/self.ev(x, 1)
        assert x.contains(self.r1)
        self.VR = self.ev(self.R, 2)
        self.w2 = (F - self.R)**2
        self.curv = -2*self.VR/self.w2                      # V'' on (R, F)

    def ev(self, x, m):
        """beta, beta', V, V', V'' (m = 0, ..., 4) of the solution on the ball x."""
        a, b = x.lower(), x.upper()
        i, j = math.floor((float(a) - self.Tf)*RATE), math.floor((float(b) - self.Tf)*RATE)
        st = self.sol.steps[i]
        if i == j:
            u = x - st.r
            assert st.span.contains(u)
            return horner(st.low[m], u)
        u = hull(a - st.r, STEP if i >= 0 else ZERO)
        assert st.span.contains(u)
        out = horner(st.low[m], u)
        st = self.sol.steps[j]
        u = hull(ZERO if j >= 0 else -STEP, b - st.r)
        assert st.span.contains(u)
        out = out.union(horner(st.low[m], u))
        n = j - i - 1
        if n > 0:
            e = n.bit_length() - 1
            lev = self.tab[m][e]
            i += 1 - self.base
            out = out.union(lev[i]).union(lev[i + n - (1 << e)])
        return out

    def split(self, y):
        """The parts of the ball y in (-oo,T], [T,R], [R,F], [F,oo), each a little enlarged."""
        R = self.R
        out = []
        if not y > T:
            out.append((0, y if y < T else hull(y.lower(), T.upper())))
        if not (y < T or y > R):
            out.append((1, y if y > T and y < R else
                        hull(y.lower() if y > T else T.lower(), y.upper() if y < R else R.upper())))
        if not (y < R or y > F):
            out.append((2, y if y > R and y < F else
                        hull(y.lower() if y > R else R.lower(), y.upper() if y < F else F.upper())))
        if not y < F:
            out.append((3, y))
        return out

    def join(self, y, s, val, slope, parts=(0, 1, 2, 3)):
        v = w = None
        for i, z in self.split(y):
            if i not in parts:
                continue
            p = val(i, z)
            v = p if v is None else v.union(p)
            if s:
                p = slope(i, z)
                w = p if w is None else w.union(p)
        return v, w

    def V_(self, i, z):
        return (self.C*z.cos() - 1 if i == 0 else self.ev(z, 2) if i == 1 else
                self.VR*(1 - sq(z - self.R)/self.w2) if i == 2 else ZERO)

    def V1_(self, i, z):
        return (-self.C*z.sin() if i == 0 else self.ev(z, 3) if i == 1 else
                self.curv*(z - self.R) if i == 2 else ZERO)

    def V2_(self, i, z):
        return -self.C*z.cos() if i == 0 else self.ev(z, 4) if i == 1 else self.curv if i == 2 else ZERO

    def V(self, x):
        """V with the extension to all numbers."""
        return apply(x, lambda y, s: self.join(y, s, self.V_, self.V1_))

    def V1(self, x):
        """V' on [T, F], at the ends from the inside."""
        return apply(x, lambda y, s: self.join(y, s, self.V1_, self.V2_, (1, 2)))

    def G(self, x):
        """1 - C cos r + V(r), which is 0 below T."""
        val = lambda i, z: ZERO if i == 0 else 1 - self.C*z.cos() + self.V_(i, z)
        der = lambda i, z: ZERO if i == 0 else self.C*z.sin() + self.V1_(i, z)
        return apply(x, lambda y, s: self.join(y, s, val, der))

    def d(self, r):
        """beta(r) for r <= r_1 and T for r >= r_1."""
        def f(y, s):
            if y > self.r1:
                return T, ZERO
            if y < self.r1:
                return self.ev(y, 0), self.ev(y, 1) if s else None
            y = hull(y.lower(), self.r1.upper())
            return self.ev(y, 0).union(T), self.ev(y, 1).union(ZERO) if s else None
        return apply(r, f)

    def k(self, r, t): return PI/2 - t + sin(t) - self.C*sin(r + t) + 2*sin(t)*self.V(r)
    def k_r(self, r, t): return -self.C*cos(r + t) + 2*sin(t)*self.V1(r)

    def Xi(self, r, t, d=None):
        d = self.d(r) if d is None else d
        return (self.C*sin(r + sin(d) - sin(t)) - sin(t) + (t - PI/2 + self.k(r, d))*cos(t)
                - self.k_r(r, d)*sin(t)*cos(t))

    def Xi_t(self, r, t, d):
        return (-self.C*cos(t)*cos(r + sin(d) - sin(t)) - (t - PI/2 + self.k(r, d))*sin(t)
                - self.k_r(r, d)*cos(2*t))

    def Xi_tt(self, r, t, d):
        x = r + sin(d) - sin(t)
        return (self.C*(sin(t)*cos(x) - sq(cos(t))*sin(x)) - sin(t) - (t - PI/2 + self.k(r, d))*cos(t)
                + 2*self.k_r(r, d)*sin(2*t))

    def M(self, p, t, a): return PI/2 - t - self.C*cos(t)*sin(p) + sin(t)*poly(p, a)


# -- boxes -----------------------------------------------------------------------------------------
def variables(box):
    n = len(box)
    return [Du(x, [ONE if i == j else ZERO for j in range(n)]) for i, x in enumerate(box)]


def positive(f, box):
    """f > 0 on the box, by one of the two enclosures."""
    w = f(*variables(box))
    if w.v > 0:
        return True
    m = [arb(x.mid()) for x in box]
    c = f(*m)
    for d, x, y in zip(w.d, box, m):
        c += d*(x - y)
    return c > 0


def cover(boxes, test, limit=10**6):
    """Halve the boxes until test(box) holds for all of them.
    Returns (proved, number of final boxes, largest number of halvings, an open box)."""
    stack, leaves, deep = [(b, 0) for b in boxes], 0, 0
    while stack:
        box, depth = stack.pop()
        if test(box):
            leaves += 1
            deep = max(deep, depth)
            continue
        if leaves + len(stack) > limit or depth > 60:
            return False, leaves, deep, [x.str(8) for x in box]
        w = [float(x.rad()) for x in box]
        i = w.index(max(w))
        for h in halves(box[i]):
            stack.append((box[:i] + [h] + box[i + 1:], depth + 1))
    return True, leaves, deep, None


def grid(*sides):
    """Boxes from (lo, hi, n) per coordinate."""
    out = [[]]
    for lo, hi, n in sides:
        out = [b + [p] for b in out for p in pieces(lo, hi, n)]
    return out
