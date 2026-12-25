"""Interval certificate for the inequalities of Section 15 of proof_direct.pdf.

Run python3 -B verify.py. Requires python-flint.
All inputs are rational numbers in this file.
"""
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

from flint import arb, ctx, fmpq

HERE = Path(__file__).resolve().parent
ctx.prec = 224


def require(ok, *message):
    if not ok:
        raise ArithmeticError(message)


def finite(*args):
    require(all(x.is_finite() for x in args), "nonfinite", args)


def rat(value):
    require(isinstance(value, (str, int, Fraction)), "input", value)
    a = Fraction(value)
    return arb(fmpq(a.numerator, a.denominator))


def bracket(a, b):
    return rat(a).union(rat(b))


def root_box(center):
    c = Fraction(center)
    r = Fraction(1, 10**11)
    return bracket(c-r, c+r)


O, I = arb(0), arb(1)
UNIT, BOTH = bracket(0, 1), bracket(-1, 1)
A = arb.pi()/2
DL, DH = rat(".7390851332151605"), rat(".7390851332151607")
D = DL.union(DH)
B, END = A-D, A+D
U = bracket("1.59349860184618", "1.59349860184619")
Y0 = root_box(".87683692369486865")
P_END = root_box("-.28390762454509216")
H = U*D.sin()
BETA = rat(".49")
TOTAL = Counter()
DEPTH = Counter()


def report(name, level=0):
    TOTAL[name] += 1
    DEPTH[name] = max(DEPTH[name], level)


# On the phase interval [-D,p]. Each division has a strictly separated denominator.
def field(z, y):
    sn, cs = z.sin_cos()
    w = 1-y*y
    b = 1-U*(y*cs+sn)
    den = 1+2*y*y-U*(3*y*cs+w*sn)
    require(den.is_finite() and den < -rat(".25"), "denominator", z, y, den)
    g = w*b/den
    gz = (w*U*(y*sn-cs)-g*U*(3*y*sn-w*cs))/den
    gy = (-2*y*b-w*U*cs-g*(4*y-U*(3*cs-2*y*sn)))/den
    finite(g, gz, gy)
    return g, gz, gy


def jets(z, y):
    require(rat(".55") < y < rat(".89"), "state", y)
    sn, cs = z.sin_cos()
    c = (1-y*y).sqrt()
    fp = (U*cs+U*y*(1-y*y)*sn-y)/c**3
    f = (1-U*y*cs)/c+U*c*sn+y*fp
    fpp = (fp-U*(y*sn/c+c*cs))/y
    g = f+1+U*sn
    gp = fp+U*cs
    gpp = fpp-U*sn
    finite(f, fp, g, gp, gpp)
    return f, fp, g, gp, gpp


def flow(length, n):
    step = length/n
    require(step > 0, "grid step")
    y = Y0
    for i in range(n):
        z0 = -D+i*step
        z = z0+UNIT*step
        tube = y+BOTH*step
        require(rat(".55") < tube < rat(".89"), "tube", i, tube)
        g, gz, gy = field(z, tube)
        require(-1 < g < 0, "tube speed", i, g)
        m = y.mid()
        require(y.contains(m), "midpoint", i)
        new = (m+step*field(z0, m)[0]+(1+step*gy)*(y-m)
               +step*step*(gz+gy*g)/2)
        finite(new)
        yield i, z0, y, z, tube, new
        y = new


d = jets(-D, Y0)[1]/(U*D)
require(DL.cos() > DL and DH.cos() < DH and 0 < DL < DH < 1, "D")
require(rat("1.238") < U < 2 and -D < P_END < 0, "price and phase")
require(0 < B < 1 and rat("1.4") < A < END < 2*A, "angles")
require(rat(".636") < d < rat(".637") and rat("1.07") < H < rat("1.074"),
        "d, H", d, H)
require(H*(1+d)-1-d > rat(".33")*(1-d), "slope to endpoint")
COEFF = [(H-1)/(d*d)] + [rat(a) for a in (".165", ".078", ".065", ".16", ".20")]
require(all(v > 0 for v in COEFF), "P coefficients")


def poly(t):
    v, a, b = COEFF[-1], O, O
    for ci in COEFF[-2::-1]:
        v, a, b = t*v+ci, v+t*a, 2*a+t*b
    return v, a, b


def profile(t):
    p, p1, p2 = poly(t)
    r = d-t
    return H*(1+t)-1-r*r*p, H+2*r*p-r*r*p1, -2*p+4*r*p1-r*r*p2


def interval(lo, hi, i, n):
    # n equal closed intervals, i starting at 0. Both endpoints can be balls.
    return lo+(hi-lo)*((i+UNIT)/n)


def center(lo, hi, i, n):
    return lo+(hi-lo)*(2*i+1)/(2*n)


def cover(name, lo, hi, accept, limit=24):
    require(lo < hi, "domain", name)
    def visit(i, depth):
        x = interval(lo, hi, i, 1 << depth)
        if accept(x):
            report(name, depth)
            return
        require(depth < limit, "undecided", name, i, depth, x)
        visit(2*i, depth+1)
        visit(2*i+1, depth+1)
    visit(0, 0)


def shape():
    def accept(t):
        _, p, pp = profile(t)
        finite(p, pp)
        return rat("1.07") < p < rat("1.238") and pp < -rat(".003")
    cover("profile", O, d, accept)
    require(profile(O)[1] > rat("1.237"), "slope at 0")


def positive_differential():
    # On a cell with the edge t=d the inequality F_t<0 suffices (Section 15.3.1).
    def visit(i, j, depth):
        n = 1 << depth
        a = interval(O, A, i, n)
        t = interval(O, d, j, n)
        x, c = a.sin_cos()
        q, p, pp = profile(t)
        finite(q, p, pp)
        if abs(p) < U:
            y = (U*U-p*p).sqrt()
            require(y > 0, "positive square root", y)
            ft = (c*(c-t)-x*(1-c*t)*p/y)*pp-x*c*y
            finite(ft)
            if j+1 == n and ft < 0:
                report("D+ integral", depth)
                return
            fa = -x*q-x*(2*c-t)*p+(c*(1-c*t)+x*x*t)*y
            am = center(O, A, i, n)
            tm = center(O, d, j, n)
            xm, cm = am.sin_cos()
            qm, pm, _ = profile(tm)
            require(abs(pm) < U, "center root")
            fm = cm*qm+cm*(cm-tm)*pm-1+xm*(1-cm*tm)*(U*U-pm*pm).sqrt()
            bound = fm+BOTH*(A/(2*n))*fa+BOTH*(d/(2*n))*ft
            finite(bound)
            if bound > 0:
                report("D+ value", depth)
                return
        require(depth < 22, "D+ undecided", i, j, depth)
        for ii in (2*i, 2*i+1):
            for jj in (2*j, 2*j+1):
                visit(ii, jj, depth+1)
    visit(0, 0, 0)


def negative_differential():
    # m is the upper bound at a knot of its affine majorant.
    knot = I/rat("1.074")
    require(rat(".636") < knot < I, "breakpoint")
    cases = [
        ((rat("1.07"), rat("1.238")),
         [(O, O), (rat(".637"), rat(".238")*rat(".637"))], rat(".0009")),
        ((-rat("1.074"), rat("1.074")),
         [(rat(".636"), rat(".074")*rat("1.636")),
          (knot, rat(".074")*(1+knot)), (I, O)], rat(".010"))
    ]
    count = 0
    for slopes, points, target in cases:
        for p in slopes:
            for t, m in points:
                def accept(a):
                    x, c = a.sin_cos()
                    x4 = (x*x)*(x*x)
                    R = 1+x*x4*(p-1)
                    if not abs(R) < U:
                        return False
                    v = -x+(1+c*t)*(U*U-R*R).sqrt()+c*x4*((c+t)*(p-1)-6*m)
                    finite(v)
                    return v > target
                cover("D- low" if len(points) == 2 else "D- high", O, A, accept)
                count += 1
    require(count == 10, "slope cases")


def match(b):
    # Enclose e(b). All derivatives returned here use b as the variable.
    x, c = b.sin_cos()
    require(x > 0, "sin b", b)
    e = UNIT
    for _ in range(6):
        m = e.mid()
        den = 1+e.cos()
        require(e.contains(m) and den > 0, "inverse domain", b, e)
        back = m+(b-x-m-m.sin())/den
        finite(back)
        require(e.overlaps(back), "empty inverse intersection", b, e, back)
        e = e.intersection(back)
    se, ce = e.sin_cos()
    require(ce > 0, "cos e", b, e)
    eb = (1-c)/(1+ce)
    ebb = (x+se*eb*eb)/(1+ce)
    k = se/x
    kb = (ce*eb-k*c)/x
    kbb = (ce*ebb-se*eb*eb-2*kb*c+k*x)/x
    vals = b-e, k, 1-eb, kb, -ebb, kbb
    finite(*vals)
    return vals


def simple_corners():
    gd = 2+2*H
    require(D+rat(".1") < A and U*(D+rat(".1")).cos() > 1
            and gd < rat("4.15") and (1-d)*(H-1) > gd/500, "small angles")
    def neg_left(b):
        L, k, *_ = match(b)
        return U*(L+D).sin()-H-k*gd > rat(".013")
    def neg_mid(b):
        L, k, *_ = match(b)
        s = U*L.sin()
        return s > rat("1.238") and s-1-k*rat("2.037") > rat(".053")
    def pos_left(b):
        L, k, *_ = match(b)
        return (1-d)*(U*(L+D).sin()-1)-k*gd > 0
    def pos_mid(b):
        L = match(b)[0]
        return 0 < L-D < 2*A
    def pos_right(b):
        L = match(b)[0]
        return 0 < L-D < 2*A and U*(L-D).sin()-1+rat(".33")*b.sin()**5 > rat(".14")
    cover("C- left", rat(".1"), rat("1.1"), neg_left)
    cover("C- middle", rat("1.1"), rat("1.4"), neg_mid)
    cover("C+ left", rat(".1"), rat(".6"), pos_left)
    cover("C+ middle", rat("1.1"), A, pos_mid)
    cover("C+ right", A, END, pos_right)


def phases_and_knots():
    n = 16384
    phases = []
    knots = [(d*i/32, profile(d*i/32)[0]) for i in range(33)]
    require(all(a[0] < b[0] for a, b in zip(knots, knots[1:])), "polynomial knots")

    def append(i, z, y):
        f, fp, g, _, _ = jets(z, y)
        phases.append((z, O if i == 0 else g))  # exact matching at -D
        if i and i % (n//32) == 0:
            r = fp/(U*z.cos())
            h = f-r*U*z.sin()
            finite(r, h)
            require(knots[-1][0] < r < 1, "knot", i, r)
            knots.append((r, h))
            if i == n:
                j = f-1-U*z.sin()
                require(j < rat(".037") and h > 1, "endpoint p", j, h)

    for i, z0, y0, _, _, ynext in flow(D+P_END, n):
        if i % (n//64) == 0:
            append(i, z0, y0)
        report("ODE to p")
    require(TOTAL["ODE to p"] == n, "coverage of [-D,p]")
    append(n, P_END, ynext)
    # An upper bound for g is substituted as a constant in b, also in the derivative.
    for i in range(1, 64):
        z = P_END+(D-P_END)*i/64
        phases.append((z, 2+2*U*z.sin()+rat(".037")))
    phases.append((D, 2+2*H))
    require(len(phases) == 129 and len(knots) == 65, "knots and phases")
    return phases, knots


def common_phases():
    phases, knots = phases_and_knots()
    test_level = rat(".0001")
    data = [(1-t, q-t) for t, q in knots]

    def visit(lo, hi, i, depth, pairs, reflected, name):
        n = 1 << depth
        b = interval(lo, hi, i, n)
        bm = center(lo, hi, i, n)
        diff = BOTH*((hi-lo)/(2*n))
        L0, k0, *_ = match(bm)
        L, k, Lb, kb, *_ = match(b)
        lam0 = bm.sin()**5 if reflected else I
        lamb = 5*b.sin()**4*b.cos() if reflected else O
        todo = list(pairs)
        for z, upper in phases:
            slope0 = U*(L0+z).sin()-1
            slopeb = U*(L+z).cos()*Lb
            cut0, cutb = k0*upper, kb*upper
            cache = {}
            def passes(j):
                if j not in cache:
                    s, m = data[j]
                    value = s*slope0-cut0+lam0*m
                    deriv = s*slopeb-cutb+lamb*m
                    lower = value+diff*deriv
                    finite(lower)
                    cache[j] = lower > test_level
                return cache[j]
            remaining = []
            for j in todo:
                if passes(j) and passes(j+1):
                    report(name, depth)
                else:
                    remaining.append(j)
            todo = remaining
            if not todo:
                return
        require(depth < 18, "no common phase", b, todo)
        visit(lo, hi, 2*i, depth+1, todo, reflected, name)
        visit(lo, hi, 2*i+1, depth+1, todo, reflected, name)

    visit(rat(".6"), rat("1.1"), 0, 0, range(32), False, "C+ table 1")
    visit(rat("1.1"), A, 0, 0, range(64), False, "C+ table 2")
    visit(A, END, 0, 0, range(32), True, "C+ table 3")


def correction_row():
    # Degree 7 coefficients for d^2 (1-u)^2 P(d*u), 0 <= u <= 1.
    row = []
    for i in range(8):
        v = O
        for j in range(min(i, 5)+1):
            v += COEFF[j]*d**(j+2)*comb(5-j, i-j)/comb(7, i)
        row.append(v)
    require(row[6].is_zero() and row[7].is_zero(), "terminal coefficients")
    return row


def certify_row(row, cell, depth=0):
    finite(*row)
    if all(v > 0 for v in row):
        report("C- Bernstein leaves", depth)
        return
    require(depth < 18, "undecided Bernstein", cell, depth, row)
    left, right = [row[0]], [row[-1]]
    while len(row) > 1:
        row = [(v+w)/2 for v, w in zip(row, row[1:])]
        left.append(row[0])
        right.append(row[-1])
    certify_row(left, cell, depth+1)
    certify_row(right[::-1], cell, depth+1)


def affine_phase():
    width = END-rat("1.4")
    n, near = 32768, 96
    h = width/n
    c0, c1 = rat(".230"), rat(".58")
    cut = rat(".62")
    require(0 < BETA*width < P_END+D, "affine phase range")
    require(d > cut and 4*c0*poly(cut)[0] > c1*c1
            and (d-cut)*COEFF[0] > c1*near*h, "contact constants")
    add = correction_row()
    t = [d*i/7 for i in range(8)]
    for i, z0, y0, z, tube, _ in flow(BETA*width, n):
        b0 = END-i*h
        b = b0-UNIT*h
        L, k, Lb, kb, Lbb, kbb = match(b)
        _, _, g, gp, gpp = jets(z, tube)
        sn, cs = (L+z).sin_cos()
        # Differentiate in delta = END-b. Lb and kb are b derivatives.
        delta = U*sn-H
        dp = U*cs*(BETA-Lb)
        finite(delta, dp)
        if i < near:
            dpp = U*(cs*Lbb-sn*(BETA-Lb)**2)
            half = ((1+d)*dpp-kbb*g+2*kb*BETA*gp-k*BETA**2*gpp)/2
            finite(half)
            require(0 < dp < c1 and half > c0, "double contact", i, dp, half)
            report("C- contact")
        else:
            require(delta > 0, "nonpositive Delta", i, delta)
            L0, k0, *_ = match(b0)
            del0 = U*(L0+z0).sin()-H
            g0 = jets(z0, y0)[2]
            start = del0-k0*g0
            deriv = dp+kb*g-k*BETA*gp
            row = [add[j]+start+t[j]*del0+UNIT*h*(deriv+t[j]*dp) for j in range(8)]
            certify_row(row, i)
            report("C- tail")
    require(TOTAL["C- contact"] == near and TOTAL["C- tail"] == n-near,
            "affine coverage")


def main():
    shape()
    positive_differential()
    negative_differential()
    simple_corners()
    common_phases()
    affine_phase()
    print("closed covers (count, maximal depth)")
    for name, count in TOTAL.items():
        print(name, count, DEPTH[name])
    print("PASS")


if __name__ == "__main__":
    main()
