"""Integer-coordinate tolerance certificate (Section 12). Run with one positive rational tolerance, optionally --threshold-only.

The full finite search is the one in ../lower_bound/witness.py. It can be very slow.
All numerical enclosures here use integers in units of 1/S. Each evaluate()
attempt starts afresh at one scale. No enclosure crosses a change of scale.
"""
import json
import runpy
import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
CENTER = tuple(map(F, ("1.593498601846173", "-.283907624539494", ".712253165880650")))
RADII = (F("1e-8"), F("1e-6"), F("1e-6"))
M = tuple(tuple(map(F, row.split())) for row in
          (".378 0 0", "-212.97 108.96 -91.78", "179.37 -91.78 80.08"))
UPPER = F(1593498601846181498, 10**18)


class Refine(Exception):
    """Inconclusive enclosure. Discard the entire attempt and refine."""


class Box:
    __slots__ = ("l", "u")

    def __init__(self, l, u):
        if type(l) is not int or type(u) is not int or l > u:
            raise ArithmeticError("invalid interval")
        self.l, self.u = l, u

    def __add__(self, y):
        return Box(self.l + y.l, self.u + y.u)

    def __neg__(self):
        return Box(-self.u, -self.l)

    def __sub__(self, y):
        return Box(self.l - y.u, self.u - y.l)

    def __mul__(self, y):
        v = (self.l*y.l, self.l*y.u, self.u*y.l, self.u*y.u)
        return Box(min(v)//S, -((-max(v))//S))

    def __rmul__(self, n):
        if type(n) is not int or n < 0:
            raise TypeError("expected nonnegative integer factor")
        return Box(n*self.l, n*self.u)

    def __truediv__(self, y):
        if type(y) is int and y > 0:
            return Box(self.l//y, -((-self.u)//y))
        if y.u < 0:
            return (-self)/(-y)
        if y.l <= 0:
            raise Refine
        return self * Box(S*S//y.u, -((-S*S)//y.l))

    def sqrt(self):
        if self.l < 0:
            raise Refine
        return Box(isqrt(S*self.l), isqrt(S*self.u)+1)

    def magnitude(self):
        return max(-self.l, self.u)


def point(x):
    t = x*S
    return Box(t.numerator//t.denominator, -((-t.numerator)//t.denominator))


def setup(scale):
    global S, ZERO, ONE, INV
    S = scale
    ZERO, ONE = Box(0, 0), Box(S, S)
    # Smallest even K with K! >= S. Store 1/i! for i = 0,...,K-1.
    INV = []
    fact = 1
    while fact < S or len(INV) % 2:
        INV.append(Box(S//fact, -((-S)//fact)))
        fact *= len(INV)


def trig(x):
    """Cosine and sine by Taylor at the grid midpoint, then Lipschitz."""
    if x.magnitude() > S:
        raise Refine
    m = (x.l+x.u)//2
    t = Box(m, m)
    y = -(t*t)
    a, b = INV[-2:]
    for i in range(len(INV)-4, -1, -2):
        a, b = INV[i]+y*a, INV[i+1]+y*b
    e = x.u-m+1
    err = Box(-e, e)
    return a+err, t*b+err


def isolate(fun, low, high):
    """The proof supplies an increasing function and a bracketed zero."""
    l, u = point(F(low)).l, point(F(high)).u
    while u-l >= 3:
        h = (u-l)//3
        for m in (l+h, u-h):
            val = fun(Box(m, m))
            if val.u < 0:
                l = m
                break
            if val.l > 0:
                u = m
                break
        else:
            # Both signs unknown. Keep the whole current bracket.
            break
    return Box(l, u)


def conv(a, b, k, first=0):
    """Coefficient k of a product, optionally skipping the first summand."""
    l = u = 0
    for i in range(first, k+1):
        x, y = a[i], b[k-i]
        v = (x.l*y.l, x.l*y.u, x.u*y.l, x.u*y.u)
        l += min(v)
        u += max(v)
    return Box(l//S, -((-u)//S))


def jet(c, x, t0, order):
    """Taylor coefficients of the scalar solution at a point or on a tube."""
    if t0.l <= 0 or t0.u >= S:
        raise Refine
    co, si = trig(x)
    A, B, t = [c*co], [c*si], [t0]
    b2, tt, cc, q, v, f = [], [], [], [], [], []
    for k in range(order):
        one = ONE if k == 0 else ZERO
        b2.append(2*one+B[k])
        tt.append(conv(t, t, k))
        cc.append(one-tt[k])
        at = conv(A, t, k)
        q.append(one-B[k]-3*at+conv(b2, tt, k))
        if k == 0 and q[0].u >= 0:
            raise Refine
        v.append(one-B[k]-at)
        f.append((conv(cc, v, k)-conv(q, f, k, 1))/q[0])
        if k == 0 and f[0].magnitude() >= 2*S:
            raise Refine
        t.append(f[k]/(k+1))
        A.append(-B[k]/(k+1))
        B.append(A[k]/(k+1))
    return t


def advance(c, start, t, end, n, order):
    h = (end-start)/n
    if h.l <= 0:
        raise Refine
    step, pad = Box(0, h.u), Box(-2*h.u, 2*h.u)
    for i in range(n):
        x = start+i*h
        wide = jet(c, x+step, t+pad, order)
        base = jet(c, x, t, order-1)
        value = wide[-1]
        for a in reversed(base):
            value = a+h*value
        t = value
    return t


def values(c, x, t):
    """Z, W, Z', W' along the profile."""
    co, si = trig(x)
    a, b = c*co, c*si
    if t.l <= 0 or t.u >= S:
        raise Refine
    tt = t*t
    cc = ONE-tt
    ell = cc.sqrt()
    v = (ONE-2*tt+a*tt*t)/(ell*cc)+b/ell
    p = (a-t)/(ell*cc)+b*t/ell
    return v-ONE-b, v+ONE+b, p-a, p+a


def evaluate(z, n, digits, order):
    setup(10**(digits+12)*n*n)
    c, s, r = map(point, z)
    start = -isolate(lambda x: x-trig(x)[0], "0", "1")
    cr, sr = trig(r)
    w = isolate(lambda x: x+trig(x)[1]-(r-sr), ".0293", ".0294")
    cw, sw = trig(w)
    j, rho = -s-r+w, sw/sr
    wp = (ONE-cr)/(ONE+cw)
    rp = (cw*wp-rho*cr)/sr
    t0 = isolate(lambda t: values(c, start, t)[1], ".8768", ".8769")
    ts = advance(c, start, t0, s, n, order)
    tj = advance(c, start, t0, j, n, order)
    Z, _, Zp, _ = values(c, s, ts)
    _, W, _, Wp = values(c, j, tj)
    return Z-rho*W, Zp+rho*Wp, -rp*W+rho*(ONE-wp)*Wp


def residual(z, eta):
    """Return rational midpoints and upper bounds on absolute residuals."""
    if not all(abs(t-a) <= h for t, a, h in zip(z, CENTER, RADII)):
        raise ArithmeticError("trial outside the anchored box")
    digits = 0
    while eta * 10**digits < 1:
        digits += 1
    order = max(2, digits+1)
    n = 128
    while True:
        try:
            boxes = evaluate(z, n, digits, order)
            if all(F(v.u-v.l, S) <= eta for v in boxes):
                mid = [F(v.l+v.u, 2*S) for v in boxes]
                bound = [F(v.magnitude(), S) for v in boxes]
                return mid, bound, n, order
        except Refine:
            pass
        n *= 2


def threshold(e):
    if not isinstance(e, F) or e <= 0:
        raise ValueError("expected a positive rational tolerance")
    if e >= F(1, 10**18):
        return UPPER-min(e, 1), {"method": "enclosure"}
    z = CENTER
    count = 0
    while True:
        count += 1
        mid, bound, n, order = residual(z, e/100000)
        a, b, d = bound
        if a+(b*b+d*d)/F(".006") < e:
            return z[0]-e/2, {"method": "anchored residual",
                              "trial": list(map(str, z)),
                              "abs_upper": list(map(str, bound)),
                              "steps_per_target": n, "order": order,
                              "trials": count}
        next_z = []
        for x, row, center, h in zip(z, M, CENTER, RADII):
            y = x-sum(u*v for u, v in zip(row, mid))
            next_z.append(min(center+h, max(center-h, y)))
        z = tuple(next_z)


def main():
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) not in (2, 3) or (len(sys.argv) == 3 and sys.argv[2] != "--threshold-only"):
        raise SystemExit("usage: tolerance.py positive_rational [--threshold-only]")
    e = F(sys.argv[1])
    r, info = threshold(e)
    result = {"tolerance": str(e), "threshold": str(r), "certificate": info}
    if len(sys.argv) == 2:
        search = runpy.run_path(str(HERE.parent / "lower_bound" / "witness.py"))["search"]
        result["witness"] = search(r)
    print(json.dumps(result))


if __name__ == "__main__":
    main()
