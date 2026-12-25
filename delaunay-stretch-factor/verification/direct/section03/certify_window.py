"""Interval certificate for Lemma 3.2 of proof_direct.pdf.

Run python3 -B certify_window.py. Requires python-flint.
All inputs are rational numbers in this file.
"""
from fractions import Fraction
from pathlib import Path

from flint import arb, ctx, fmpq

HERE = Path(__file__).resolve().parent
ctx.prec = 160
N = 131072


def rational(value):
    r = Fraction(value)
    return arb(fmpq(r.numerator, r.denominator))


def closed(left, right):
    return rational(left).union(rational(right))


def box(mid):
    r = Fraction(1, 10**11)
    return closed(Fraction(mid) - r, Fraction(mid) + r)


def require(test, name, index=None):
    if not test:
        raise ArithmeticError((name, index))


def certify():
    # The closed box of Lemma 2.2.
    v = box("1.5934986018461821")
    y = box("0.87683692369486865")
    p = box("-0.28390762454509216")
    s = box("0.65354083008355601")
    t = box("0.029354059313043454")
    q = -p - s - t
    dlo, dhi = "0.7390851332151605", "0.7390851332151607"
    require(rational(dlo).cos() > rational(dlo), "lower D")
    require(rational(dhi).cos() < rational(dhi), "upper D")
    D = closed(dlo, dhi)
    T = rational("0.456")
    require(-D < q and q < p and p < -D+T and p < 0, "phase order")
    require(v > 1 and v < rational("1.6"), "price")
    require(t > 0 and t < rational(".55") and s > rational(".65")
            and s < 1 and t/s < rational(".046"), "controls")
    half = arb.pi()/2
    b = rational(".68")
    require(half > rational("1.57") and 2*D < rational("1.50"), "angle scales")
    require(y.asin() > half-D and t.asin() < b and b < half, "entry angles")
    lo, hi, late = rational(".55"), rational(".89"), rational(".65")

    def inside(left, right, lower, upper, name):
        require(rational(lower) < left and right < rational(upper), name)

    # Extremal limiting angles, with the ranges of x checked below.
    inside(-D-lo.acos(), p-hi.acos(), "-1.75", "-.74", "first upper")
    inside(-D+hi.acos(), p+lo.acos(), "-.28", ".72", "first lower")
    inside(q+late.acos(), p+lo.acos(), ".45", "1.96", "later positive")
    inside(-p+late.acos(), -q+lo.acos(), ".45", "1.96", "later magnitude")
    inside(p+s.acos(), p+s+t+t.acos(), ".45", "1.96", "contact fan")
    inside(q+half-b, q+half+b, ".45", "1.96", "closing fan")

    # Enclose sigma at each endpoint, and on each entire closed time cell.
    step = T/N
    unit, sym = closed(0, 1), closed(-1, 1)
    late_count = 0
    for i in range(N):
        z = -D + (i+unit)*step
        x = y + sym*step
        require(x.is_finite() and lo < x and x < hi, "global range", i)
        if not (z < q):
            late_count += 1
            require(x < late, "late range", i)
        sn, cs = z.sin(), z.cos()
        r = 1-x*x
        den = 1+2*x*x-v*(3*x*cs+r*sn)
        require(den.is_finite() and den < rational("-.25"), "denominator", i)
        field = r*(1-v*(x*cs+sn))/den
        require(field.is_finite() and -1 < field and field < 0, "field", i)
        y = y + step*field
    require(y.is_finite() and lo < y and y < late, "final enclosure")
    require(0 < late_count < N, "late cells")
    print("PASS: all scalar and direction tests")
    print("closed cells", N, "including possible late cells", late_count)


if __name__ == "__main__":
    certify()
