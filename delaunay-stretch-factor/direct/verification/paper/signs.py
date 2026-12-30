"""The sign of E: Lemma 6.8 (the corner) and Proposition 6.7.

The boxes have the coordinates A, y, phi. The number a is enclosed with the first equation of Lemma
6.5, and y is narrowed with the second one, H = 0. For each box the angles t in [T, A] are divided into
intervals. On each interval E > 0 is proved, or one of the inequalities of Lemma 6.6 fails, or Lemma 6.8
applies. There are three cases: T <= y <= F, F <= y <= pi, and y = F, where g runs through all numbers
between the two one-sided derivatives of G."""
from functions import *

fn = None                                      # the Functions, set by verify.py
EPS = num(1, 10**4)
CORNER = hull(dec('2.066'), dec('2.079'))
BELOW, ABOVE, AT_F = 0, 1, 2


def var(x, i, n): return Du(x, [ONE if j == i else ZERO for j in range(n)])
def small(x): return x > num(1, 1000) or x < -num(1, 1000)


def lower(*x):
    """The smallest lower end of some balls."""
    out = x[0].lower()
    for a in x[1:]:
        if a.lower() < out:
            out = a.lower()
    return out


def upper(*x):
    """The smallest upper end of some balls."""
    out = x[0].upper()
    for a in x[1:]:
        if a.upper() < out:
            out = a.upper()
    return out


def G_values(y, case):
    """G, g and the derivative of g on the ball y."""
    C = fn.C
    if case == ABOVE:
        return 1 - C*y.cos(), C*y.sin(), C*y.cos()
    if case == AT_F:
        return 1 - C*F.cos(), hull(C*F.sin() + fn.curv*(F - fn.R), C*F.sin()), ZERO
    out = None
    for i, z in fn.split(y):
        if i in (1, 2):
            v = 1 - C*z.cos() + fn.V_(i, z), C*z.sin() + fn.V1_(i, z), C*z.cos() + fn.V2_(i, z)
            out = v if out is None else tuple(p.union(q) for p, q in zip(out, v))
    return out


class State:
    """The quantities of Lemma 6.5 that do not depend on t; A, y, p are balls or Du's."""

    def __init__(self, A, y, p, case):
        C = fn.C
        if isinstance(y, Du):
            G, g, g1 = G_values(y.v, case)
            G, g = y.chain(G, g), y.chain(g, g1)
        else:
            G, g, _ = G_values(y, case)
        e = eta(A)
        self.sA, self.cA, se, ce = sin(A), cos(A), sin(e), cos(e)
        e1 = (1 - self.cA)/(1 + ce)
        self.eta, self.G, self.g = e, G, g
        self.kappa, self.cot = se/self.sA, self.cA/self.sA
        self.r = PI - y - A + e
        theta = self.r - p
        self.sp, self.cp, self.ct = sin(p), cos(p), cos(theta)
        self.omega = 2*sq(sin(theta/2))
        self.N = -cos(y - e) + 2*se*g/C
        self.H0 = 2*((self.sA*ce*e1 - self.cA*se)*G - self.sA*se*(1 - e1)*g)
        self.H = self.H0 - C*self.omega*self.sp

    def E(self, t):
        """The first line of E and the factor of C Omega in the second one."""
        C, s, k = fn.C, sin(t), cos(t)
        return (-(1 - k)*(1 + C*cos(self.r + t)) + 2*k*self.kappa*(self.G + self.g*s),
                (s + k*self.cot)*self.sp + k*(k - s*self.cot)*self.cp)

    def total(self, t):
        a, b = self.E(t)
        return a + fn.C*self.omega*b


def spread(q, dev):
    """The terms of the mean value form that come from the deviations."""
    out = ZERO
    for a, b in zip(q.d, dev):
        out += a*b
    return out


class Bounds:
    """The inequalities of Lemma 6.6 on the box (A, p, a) for one number Y in [T, F]."""

    def __init__(self, A, y, p, a):
        Y = arb(y.mid())
        if not Y > T:
            Y, G = T, ZERO
        elif not Y < F:
            Y, G = F, 1 - fn.C*F.cos()
        else:
            G = fn.G(Y)
        self.p, self.a = p, a
        self.pm, self.am = arb(p.mid()), arb(a.mid())
        self.dev = [A - arb(A.mid()), p - self.pm, a - self.am]

        def L(A, p, a):
            e = eta(A)
            r = PI - Y - A + e
            th = r - p
            return (1 - fn.C*cos(r) + 2*sin(e)/sin(A)*G
                    + 2*fn.C*sq(sin(th/2))*sin(p)*cos(A)/sin(A) + fn.C*a*sin(th))
        self.L = L(var(A, 0, 3), var(p, 1, 3), var(a, 2, 3))
        self.Lm = L(arb(A.mid()), self.pm, self.am)

    @staticmethod
    def data(r, tau):
        """x = r + sin d, k(r, d) and its derivative with respect to x, for d = min(tau, d(r))."""
        d = fn.d(r)
        d = d if d < tau else tau if d > tau else hull(lower(d, tau), upper(d, tau))
        return r + d.sin(), fn.k(r, d), fn.k_r(r, d)

    def gap(self, tau, sign, r, rm):
        """sin(tau) (L(A,Y;p,a) - sign Q_tau(r;p,sign a)) for all r in a ball; rm is a point of the ball."""
        C, s, k = fn.C, tau.sin(), tau.cos()
        x, v, q = self.data(r, tau)
        xm, vm, _ = (x, v, q) if rm is r else self.data(rm, tau)

        def Q(p, a, x, v):
            h = k*cos(p) + sign*s*a
            return tau - PI/2 + C*k*sin(p) + v - C*h*sin(p + s - x)
        w = s*self.L - sign*Q(var(self.p, 1, 3), var(self.a, 2, 3), x, v)
        out = s*self.Lm - sign*Q(self.pm, self.am, xm, vm) + spread(w, self.dev)
        if rm is not r:
            h = k*self.p.cos() + sign*s*self.a
            out -= sign*(q + C*h*(self.p + s - x).cos())*(x - xm)
        return out

    def fails_b(self, sigma):
        """L(A,Y;p,a) + Q_sigma(r;p,-a) <= 0 for one r."""
        for r in (T, F):
            if self.gap(sigma, -1, r, r) <= 0:
                return True
        lo, hi = float(T), float(F)                          # a point r where Q_sigma is small
        s = float(sigma.sin())
        h = float(sigma.cos())*math.cos(float(self.pm)) - s*float(self.am)
        for _ in range(8):
            r = (lo + hi)/2
            x, _, q = self.data(arb(r), sigma)
            if float(q) + float(fn.C)*h*math.cos(float(self.pm) + s - float(x)) > 0:
                hi = r
            else:
                lo = r
        r = arb((lo + hi)/2)
        return bool(self.gap(sigma, -1, r, r) <= 0)

    def fails_a(self, tau, r, depth=0):
        """L(A,Y;p,a) <= Q_tau(r;p,a) at every r where Q_tau can have its minimum."""
        s = tau.sin()
        x, _, q = self.data(r, tau)
        w = q + fn.C*(tau.cos()*self.p.cos() + s*self.a)*(self.p + s - x).cos()
        if (r > T and w > 0) or (r < F and w < 0):           # Q_tau increases or decreases
            return True
        if self.gap(tau, 1, r, arb(r.mid())) <= 0:
            return True
        if depth >= 16 or 2*float(r.rad()) < max(float(self.p.rad()), float(self.a.rad())):
            return False
        return all(self.fails_a(tau, h, depth + 1) for h in halves(r))


class Count:
    def __init__(self): self.boxes = self.depth = self.times = self.corner = 0


def times(z, m, box, dev, a, t, case, got, store, depth=0):
    """The assertion for the box and all angles in the ball t with t <= A; got counts the intervals."""
    A, y, p = box
    if t > A:
        return True
    if (case == BELOW and A > F - EPS and y < T + 2*EPS and abs(p - T) < 10*EPS
            and t > CORNER.lower() and t < CORNER.upper()):
        got[0] += 1
        got[1] += 1
        return True
    e = z.total(var(t, 3, 4))
    ok = e.v > 0
    if not ok:                                               # E - lam H, with H = 0
        tm = arb(t.mid())
        lam = ZERO
        if case != AT_F and (z.H.d[1] > num(1, 100) or z.H.d[1] < -num(1, 100)):
            lam = arb((e.d[1]/z.H.d[1]).mid())
        ok = m.total(tm) - lam*m.H + spread(e - lam*z.H, dev + [t - tm]) > 0
    size, width = 2*max(float(x.rad()) for x in box), 2*float(t.rad())
    if not ok and size > 1/8:
        return False
    if not ok and width <= 1/4:
        if not store:
            store.append(Bounds(A, y, p, a))
        top = arb(t.upper())
        s = arb(lower(PI - top, fn.b))
        ok = store[0].fails_b(s if s > T else T)
        if not ok and top < PI - fn.b:
            ok = store[0].fails_a(top if top > T else T, hull(T.lower(), F.upper()))
    if ok:
        got[0] += 1
        return True
    if width <= size/2 or depth > 32:
        return False
    return all(times(z, m, box, dev, a, h, case, got, store, depth + 1) for h in halves(t))


def narrow(z, a, y):
    """The numbers a that the equations allow, or None if there are none."""
    if y + z.eta.v > PI or z.H.v > 0 or z.H.v < 0:
        return None
    h = z.cA.v*z.cp.v + z.sA.v*a
    if not (h*z.ct.v).overlaps(z.N.v):
        return None
    if z.ct.v > num(1, 200) or z.ct.v < -num(1, 200):
        q = z.N.v/z.ct.v
        if not q.overlaps(h) or not q.overlaps(arb(0, 1)):
            return None
        q = (q.intersection(arb(0, 1)) - z.cA.v*z.cp.v)/z.sA.v
        if not q.overlaps(a):
            return None
        a = q.intersection(a)
    return a


def closed_box(box, case, cnt):
    """The assertion of Proposition 6.7 for one box. It may first be made smaller."""
    A, y, p = box
    a = arb(0, sin(p).abs_upper())
    for turn in range(3):
        z = State(var(A, 0, 4), var(y, 1, 4), var(p, 2, 4), case)
        a = narrow(z, a, y)
        if a is None:
            return True, box
        mid = [arb(x.mid()) for x in (A, y, p)]
        if not (mid[0] > T and mid[0] < F):
            break
        if case == BELOW and not (mid[1] > T and mid[1] < F) or case == ABOVE and not (mid[1] > F and mid[1] < PI):
            break
        if case == AT_F:
            mid[1] = y
        m = State(*mid, case)
        dev = [u - v for u, v in zip((A, y, p), mid)]
        if case != AT_F:
            h = m.H + z.H.d[0]*dev[0] + z.H.d[2]*dev[2]
            q = h + z.H.d[1]*dev[1]
            if q > 0 or q < 0:
                return True, box
            if turn < 2 and small(z.H.d[1]):
                new = mid[1] - h/z.H.d[1]
                if not new.overlaps(y):
                    return True, box
                new = new.intersection(y)
                if float(new.rad())*4 < float(y.rad())*3:
                    y = new
                    continue
        got = [0, 0]
        if times(z, m, (A, y, p), dev, a, hull(T.lower(), upper(A, F)), case, got, []):
            cnt.times += got[0]
            cnt.corner += got[1]
            return True, box
        break
    return False, [A, y, p]


def search(box, case, cnt, depth=0):
    ok, box = closed_box(box, case, cnt)
    if ok:
        cnt.boxes += 1
        cnt.depth = max(cnt.depth, depth)
        return
    if depth >= 60:
        raise ArithmeticError('open box %s' % [x.str(10) for x in box])
    w = [float(x.rad()) for x in box]
    if case == AT_F:
        w[1] = 0.
    i = w.index(max(w))
    for h in halves(box[i]):
        search(box[:i] + [h] + box[i + 1:], case, cnt, depth + 1)


def corner(parts=32):
    """The inequalities in the proof of Lemma 6.8."""
    A, y, p = hull(F - EPS, F), hull(T, T + 2*EPS), hull(T - 10*EPS, T + 10*EPS)
    z = State(var(A, 0, 3), var(y, 1, 3), var(p, 2, 3), BELOW)
    e, e1 = z.eta.v, z.eta.d[0]
    e2 = (A.sin() + e.sin()*sq(e1))/(1 + e.cos())
    s = PI - CORNER
    s = hull(lower(s, fn.b), upper(s, fn.b))                 # min(b, pi - t)
    out = [("0 < eta'' < 2", e2 > 0 and e2 < 2),
           ('|cot A| < 1, cot A + cot sigma < -0.3',
            abs(z.cot.v) < 1 and z.cot.v + s.cos()/s.sin() < -num(3, 10)),
           ('sin phi > 0.7', z.sp.v > num(7, 10)),
           ('d_y H0 > 1.8, d_A H0 < 1', z.H0.d[1] > num(18, 10) and z.H0.d[0] < 1)]
    good = True
    for t in pieces(CORNER.lower(), CORNER.upper(), parts):
        E0, Z = z.E(t)
        lam = E0.d[1]/z.H0.d[1]
        low = (fn.C*(Z.v + lam*z.sp.v)).lower()
        good = good and -E0.d[0] + lam*z.H0.d[0] + 72*EPS*(low if low < 0 else ZERO) > 0
    out.append(('the last inequality on %d intervals' % parts, good))
    return out


def first_boxes():
    """(case, box)"""
    lo, hi, pi = T.lower(), F.upper(), PI.upper()
    out = []
    for A in pieces(lo, hi, 8):
        for p in pieces(0, pi, 2):
            out += [(BELOW, [A, hull(lo, hi), p]), (ABOVE, [A, hull(F.lower(), pi), p]), (AT_F, [A, F, p])]
    return out
