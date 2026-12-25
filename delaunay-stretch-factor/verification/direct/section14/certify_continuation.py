"""Interval certificate for the constants, the second and the third statement of
Lemma 14.4 and for Lemma 14.5 of proof_direct.pdf.

Run python3 -B certify_continuation.py. Requires python-flint.
All inputs are rational numbers in this file.
"""
from fractions import Fraction as Fr
from math import factorial, comb

from flint import arb, ctx, fmpq

ctx.prec = 192


def num(x):
    f = Fr(x)
    return arb(fmpq(f.numerator, f.denominator))


def hull(lo, hi):
    return num(lo).union(num(hi))


def box(x):
    m, r = Fr(x), Fr(1, 10**11)
    return hull(m-r, m+r)


def check(ok, *details):
    if not ok:
        raise ArithmeticError(details)


def finite(*vals):
    check(all(v.is_finite() for v in vals), "nonfinite", vals)


def pos(v, *details):
    check(v.is_finite() and v > 0, *details, v)


ZERO = arb(0)
UNIT, SYM = hull(0, 1), hull(-1, 1)
U = box("1.5934986018461821")
SIG0 = box("0.87683692369486865")
P0 = box("-0.28390762454509216")
S0 = box("0.65354083008355601")
T0 = box("0.029354059313043454")
Q0 = -P0-S0-T0
DLO, DHI = num(".7390851332151605"), num(".7390851332151607")
D = DLO.union(DHI)
SPAN_END = num(".684")
NS, NP, NT = 512, 16384, 16384
counts = dict(span=0, phase=0, tail=0, bracket=0, polynomial=0,
              derivative=0, leaves=0, depth=0)


def constants():
    check(DLO.cos() > DLO and DHI.cos() < DHI, "D")
    check(1 < U < num("1.6") and -D < Q0 < P0 < -D+num(".456") < 0,
          "root")
    check((S0.asin()/2).tan() < num("3/8"), "range of eta")
    check(0 < S0+T0 < SPAN_END and D.tan() < 1 and U*D.cos() > 1,
          "L_* and D")


# At v=L^2/4, J=(1-sinc(sqrt(v)))/v, K=(sinc(sqrt(v))-cos(sqrt(v)))/v.
# Maclaurin coefficients of J,K,dK/dv. Each omitted tail is < 10^(-20).
def coeffs(i):
    return (num(Fr((-1)**i, factorial(2*i+3))),
            num(Fr((-1)**i*(2*i+2), factorial(2*i+3))),
            num(Fr((-1)**(i+1)*(i+1)*(2*i+4), factorial(2*i+5))))


SERIES = list(reversed([coeffs(i) for i in range(10)]))
REM = SYM*num("1e-20")


def span(L):
    v = L*L/4
    check(v.is_finite() and abs(v) < num("1/8"), "span series argument", L)
    J, K, Kv = SERIES[0]
    for a, b, c in SERIES[1:]:
        J, K, Kv = a+v*J, b+v*K, c+v*Kv
    J, K, Kv = J+REM, K+REM, Kv+REM
    A = 1-v*J
    d = A-v*K
    pos(d, "cosine", L)
    X = (1+A)*J+(A/d)**2
    Y = A*(K+1/d**3)
    Yv = -K*(K+1/d**3)/2+A*(Kv+3*A/(2*d**4))
    pos(X, "X", L)
    pos(Y, "Y", L)
    pos(1-v*X, "square", L)
    h = (1-v*X).sqrt()
    H = h*X/(2*Y)
    R0 = X/(4*(1+h)**2)
    Mp = h-H*(1+v*Y/(h*h)+2*v*Yv/Y)
    finite(R0, H, Mp)
    pos(H, "M/L", L)
    pos(R0, "R/L^2", L)
    return R0, H, L*H, Mp


def span_tests():
    for i in range(NS):
        L = SPAN_END*((i+UNIT)/NS)
        mp = span(L)[3]
        check(num(".28") < mp < num(".51"), "M'", i, mp)
        counts["span"] += 1


# The differential equation for sigma, enclosed as in Section 14.7.1. All
# inequalities on tubes include both endpoints.
def field(z, y):
    sn, cs = z.sin_cos()
    w = 1-y*y
    b = 1-U*(y*cs+sn)
    den = 1+2*y*y-U*(3*y*cs+w*sn)
    check(den.is_finite() and den < -num(".25"), "ODE denominator", z, y)
    G = w*b/den
    Gz = (w*U*(y*sn-cs)-G*U*(3*y*sn-w*cs))/den
    Gy = (-2*y*b-w*U*cs-G*(4*y-U*(3*cs-2*y*sn)))/den
    finite(G, Gz, Gy)
    return G, Gz, Gy


def jets(z, y):
    check(num(".55") < y < num(".89"), "state", y)
    sn, cs = z.sin_cos()
    d = (1-y*y).sqrt()
    fp = (U*cs+U*y*(1-y*y)*sn-y)/d**3
    f = (1-U*y*cs)/d+U*d*sn+y*fp
    fpp = (fp-U*(y*sn/d+d*cs))/y
    g = f+1+U*sn, fp+U*cs, fpp-U*sn
    j = f-1-U*sn, fp-U*cs, fpp+U*sn
    finite(*g, *j)
    return g, j


def tubes(length, n):
    step = length/n
    pos(step, "step")
    y = SIG0
    for i in range(n):
        z0 = -D+i*step
        z = z0+UNIT*step
        tube = y+SYM*step
        G, Gz, Gy = field(z, tube)
        check(-1 < G < 0, "speed", i, G)
        yield i, z0, y, z, tube, step
        mid = y.mid()
        check(y.contains(mid), "midpoint", i)
        y = (mid+step*field(z0, mid)[0]+(1+step*Gy)*(y-mid)
             +step*step*(Gz+Gy*G)/2)
        finite(y)


def phase_tests():
    for i, _, _, z, tube, _ in tubes(num(".456"), NP):
        (g, gp, gpp), (j, jp, jpp) = jets(z, tube)
        check(gp > 0 and gpp > 0 and gpp < 2*gp, "g on [-D,p]", i)
        check(j > 0 and jp < 0 and jpp > -2*jp, "j on [-D,p]", i)
        A1 = 1-g*gpp/gp**2
        check(num(".8") < A1 < num("1.1"), "alpha' on [-D,p]", i, A1)
        counts["phase"] += 1


# Convert ordinary coefficients of a degree <= 4 polynomial to Bernstein
# coefficients on [a,b], using the affine change u=a+(b-a)t.
def matrix(a, b):
    a, b = Fr(a), Fr(b)
    return [[num(sum(Fr(comb(i, l)*comb(j, l), comb(4, l))
                     * a**(j-l)*(b-a)**l for l in range(min(i, j)+1)))
             for j in range(5)] for i in range(5)]


SMALL = matrix(0, ".305")
LARGE = matrix(".305", "3/8")
FULL = matrix(0, "3/8")


def bernstein(mat, values):
    return tuple(sum(m*v for m, v in zip(row, values)) for row in mat)


def split(c):
    l, r = [c[0]], [c[-1]]
    while len(c) > 1:
        c = tuple((a+b)/2 for a, b in zip(c, c[1:]))
        l.append(c[0])
        r.append(c[-1])
    return tuple(l), tuple(reversed(r))


def cover(i, a, b=None, delta=None, depth=0):
    # Certify a alone, or a+delta*b with separate subdivision to keep
    # the common variation in phase. Fail if any required child fails.
    ranges = a if b is None else tuple(x+delta*y for x, y in zip(a, b))
    finite(*ranges)
    if all(t > 0 for t in ranges):
        counts["leaves"] += 1
        counts["depth"] = max(counts["depth"], depth)
        return
    check(depth < 16, "support", i, b is None, ranges)
    al, ar = split(a)
    bl, br = (None, None) if b is None else split(b)
    cover(i, al, bl, delta, depth+1)
    cover(i, ar, br, delta, depth+1)


def inverse_step(guess, target):
    # L_i is already known to be in guess. Intersect with two successive
    # mean-value enclosures, checking all denominators explicitly.
    for _ in range(2):
        m = guess.mid()
        check(guess.contains(m) and 0 < m < SPAN_END, "inverse center", m)
        derivative = span(guess)[3]
        pos(derivative, "inverse derivative")
        new = m+(target-span(m)[2])/derivative
        finite(new)
        check(guess.overlaps(new), "inverse intersection", guess, new)
        guess = guess.intersection(new)
    finite(guess)
    return guess


def tail_tests():
    # Q from -D to q. The step of L(Q) lies strictly between 1 and 4
    # times the Q step, by the two derivative bounds proved above.
    Li = ZERO
    for i, Qi, yi, Q, tube, step in tubes(D+Q0, NT):
        (g0, g1, _), _j = jets(Qi, yi)
        pos(g1, "inverse target", i)
        if i:
            Li = inverse_step(Li+step*hull(1, 4), g0/g1)
        L = Li+step*hull(0, 4)
        R0, H, _, Mp = span(L)
        (g, gp, gpp), _j = jets(Q, tube)
        pos(gp, "g' at Q", i)
        Ap = 1-g*gpp/gp**2
        pos(Ap, "A' at Q", i)
        Qp = Mp/Ap
        check(0 < Qp < num(".64"), "Q'", i)
        z = -Q-L
        j = L*L*R0*g
        v = L*L*R0*gp
        jpp_norm = R0*(gp/H+L*gpp*Qp)/(1+Qp)
        jpp = L*jpp_norm
        sn, cs = z.sin_cos()
        gp_new = 2*U*cs-v
        finite(z, j, v, jpp_norm, jpp, gp_new)
        check(jpp_norm > 2*L*R0*gp, "j on [p,D]", i)
        check(gp_new > 0 and jpp-2*U*sn < 2*gp_new, "g on [p,D]", i)

        # The polynomials (14.11) in eta=tan(arcsin(y)/2). The phase z=P is
        # decreasing in Q. The endpoint i is its larger value.
        if U*sn > 1 and U*cs > 1:
            counts["bracket"] += 1
        else:
            zi = -Qi-Li
            Ri = Li*Li*span(Li)[0]
            ji, vi = Ri*g0, Ri*g1
            si, ci = zi.sin_cos()
            val = (ji, 2*vi, -2+2*U*si, 4*U*ci-2*vi, -2-2*U*si-ji)
            der = (-v, -2*jpp, 2*U*cs, -4*U*sn+2*jpp, -gp_new)
            finite(*val, *der)
            mat = FULL
            if i >= NT-NT//128:
                mat = SMALL
                cover(i, bernstein(LARGE, der))
                counts["derivative"] += 1
            cover(i, bernstein(mat, val), bernstein(mat, der), -5*step*UNIT)
            counts["polynomial"] += 1
        counts["tail"] += 1


def main():
    constants()
    span_tests()
    phase_tests()
    tail_tests()
    check(counts["span"] == NS and counts["phase"] == NP and counts["tail"] == NT
          and counts["bracket"]+counts["polynomial"] == NT
          and counts["derivative"] == NT//128, "coverage", counts)
    print("PASS", counts)


if __name__ == "__main__":
    main()
