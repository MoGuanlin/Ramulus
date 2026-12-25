"""Interval certificate for Lemma 7.3 of proof_chains.pdf and for the inequalities
used in Sections 7.4 to 7.6. Run python3 -B certify.py.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import sys
import flint
from flint import arb, arb_series, ctx, fmpq

HERE = Path(__file__).resolve().parent
FILE = HERE / "certificate.json"
ctx.prec = 192
ctx.cap = 8
N = 1024


def R(x):
    if isinstance(x, arb):
        return x
    a = Fraction(x)
    return arb(fmpq(a.numerator, a.denominator))


def closed(a, b):
    return R(a).union(R(b))


def box(center, radius):
    c, r = Fraction(center), Fraction(radius)
    return closed(c - r, c + r)


def require(ok, where):
    if not ok:
        raise ArithmeticError(where)


def encode(x):
    require(x.is_finite(), "nonfinite ball")
    return [[int(t) for t in z.man_exp()] for z in (x.mid(), x.rad())]


out = {"precision": ctx.prec, "series_cap": ctx.cap, "cells_per_flow": N,
       "flows": {}, "checks": {}, "inputs": {}}


def test(name, x, lo=None, hi=None):
    x = R(x)
    require(name not in out["checks"] and x.is_finite(), name)
    if lo is not None:
        require(x > R(lo), name + " lower: " + str(x))
    if hi is not None:
        require(x < R(hi), name + " upper: " + str(x))
    out["checks"][name] = [encode(x), str(lo), str(hi)]


def positive(name, x):
    test(name, x, 0)


dl, dh = "0.7390851332151606", "0.7390851332151607"
positive("D left sign", R(dl).cos() - R(dl))
positive("D right sign", R(dh) - R(dh).cos())
D = closed(dl, dh)
U = closed("1.59349860184618", "1.59349860184619")
w, p, s, t = [box(c, "1e-11") for c in
              ("0.87683692369486865", "-0.28390762454509216",
               "0.65354083008355601", "0.029354059313043454")]
q = -p - s - t
a = closed(".712665", ".712667")
for tag, value in zip(("D", "U", "sigma0", "p", "s", "t", "q", "a"),
                      (D, U, w, p, s, t, q, a)):
    out["inputs"][tag] = encode(value)
test("order q+D", q+D, 0, 1)
test("order p-q", p-q, 0, 1)
test("p", p, "-.29", "-.28")
test("s", s, ".65", ".66")
test("t", t, ".029", ".030")
test("a", a, ".71", ".72")


def field(theta, z, h):
    # Phase derivatives of (sigma, width, mean, midpoint x, midpoint y).
    c, d = theta.cos(), theta.sin()
    b = 1-z*z
    root = b.sqrt()
    den = 1+2*z*z-U*(3*z*c+b*d)
    g = b*(1-U*(z*c+d))/den
    return (g, -h/z, h/(z*root), h*c/root-h*root*d/z, h*d/root+h*root*c/z)


def jets(theta, z, h):
    rows = [[z], [h], [R(0)], [R(0)], [R(0)]]
    for j in range(6):
        vec = field(arb_series([theta, 1]), arb_series(rows[0]), arb_series(rows[1]))
        for row, series in zip(rows, vec):
            require(series.prec > j, "series truncation")
            coeff = series[j]/(j+1)
            require(coeff.is_finite(), "bad series coefficient")
            row.append(coeff)
    return rows


def flow(name, lo, hi, z0):
    # For each fixed set of parameters the phase grid is equally spaced.
    step = (hi-lo)/N
    positive(name+" step", step)
    dt = step*closed(0, 1)
    y = [z0, R(1), R(0), R(0), R(0)]
    ranges = {}
    trace = hashlib.sha256()
    for i in range(N):
        start = lo+i*step
        z, h = y[:2]
        P = start+dt
        Z = z+box(0, ".0015")
        H = h+box(0, ".003")
        den = 1+2*Z*Z-U*(3*Z*P.cos()+(1-Z*Z)*P.sin())
        require(Z > 0 and Z < 1 and H > 0 and den < 0, name+" tube domain")
        g, l = field(P, Z, H)[:2]
        T, J = z+dt*g, h+dt*l
        require(Z.contains_interior(T) and H.contains_interior(J), name+" inclusion")
        data = dict(theta=P, tube_sigma=Z, tube_h=H, denominator=den, G=g,
                    sigma=T, short=T.asin()+P, long=T.asin()-P)
        for key, x in data.items():
            require(x.is_finite(), name+" range")
            ranges[key] = x if i == 0 else ranges[key].union(x)
        b, r = jets(start, z, h), jets(P, T, J)
        y = [y[k]+sum(b[k][j]*step**j for j in range(1, 6))+r[k][6]*step**6
             for k in range(5)]
        trace.update(json.dumps([encode(x) for x in (P, Z, H, den, T, J, *y)],
                                separators=(",", ":")).encode("ascii")+b"\n")
    z, h, mean, X, Y = y
    out["flows"][name] = {"tube_and_endpoint_sha256": trace.hexdigest(),
                          "endpoint": [encode(x) for x in y],
                          "ranges": {k: encode(x) for k, x in ranges.items()}}
    test(name+" tube sigma", ranges["tube_sigma"], 0, ".9")
    positive(name+" tube width", ranges["tube_h"])
    test(name+" denominator", ranges["denominator"], None, 0)
    test(name+" G", ranges["G"], -1, 0)
    return dict(z=z, short=mean-1+h, long=mean+1-h,
                x=X+h*hi.sin()-lo.sin(), y=Y-h*hi.cos()+lo.cos(),
                radius=h/s, next=h*t/s, ranges=ranges)


first = flow("prefix", -D, q, w)
base = flow("initial", -D, p, w)
repeat = flow("repeat", q, p, first["z"])

# The extra radii below already cover the replacement by finite circles.
epsA = box(0, ".001")
eps = box(0, ".0000000024")
test("arcsine derivative", 1/(1-R(".9")**2).sqrt(), 0, 3)
test("angular error", 3*(12*R("1e-24")+R(".9")*12*R("1e-12")), 0, ".001")
for tag, vals, bound in [("initial", base, "1.82"), ("repeat", repeat, "1.10")]:
    test(tag+" frozen short angles", vals["ranges"]["short"]+epsA, ".27", ".34")
    test(tag+" frozen long angles", vals["ranges"]["long"]+epsA, ".87", bound)
test("initial long start", w.asin()+D+epsA, "1.08")
test("initial long end", base["z"].asin()-p+epsA, None, "1.08")
test("initial short length", D*base["short"]+eps, ".175", ".177")
test("initial long length", D*base["long"]+eps, 0, ".89")
test("initial long x", D*base["x"]+eps, ".830", ".831")
test("first switch radius", D*base["radius"], ".590", ".593")
test("h1", D*base["next"], 0, ".018")
test("repeat short length", repeat["short"]+eps, ".0435")
test("repeat long length", repeat["long"]+eps, 0, ".395")
B = R(".15")
test("repeat long projection", (repeat["x"]+eps)*B.sin()+(repeat["y"]+eps)*B.cos(),
     ".263")
test("repeat switch radius", repeat["radius"], "1.260", "1.263")
test("width multiplier", repeat["next"], 0, ".0372")

pi = arb.pi()
k = R(3).sqrt()/2
test("k", k, ".866", ".867")
root_end = pi/2-2*D
test("root end", root_end, ".092", ".093")
C, V = (-p+s.asin(), q+t.asin()), (-q+a.asin(), -q-a)
test("C start", C[0], ".996", ".997")
test("C end", C[1], "-.370", "-.369")
test("VS start", q+a.asin(), ".394", ".395")
test("VS end", q+a, ".313", ".314")
test("VL start", V[0], "1.192", "1.193")
test("VL end", V[1], "-.314", "-.313")
for name, (top, bot) in [("C", C), ("VL", V)]:
    test(name+" arc angle", top-bot, 0, "1.508")
    positive(name+" x advance", bot.cos()-top.cos())
test("tail mean multiplier", 1/(1-R(".9")**2).sqrt(), 0, "2.5")
test("right top x", 1+R(".177")+R(".064"), 0, "1.25")
test("right bottom x", R(".831")+R(".593")*(1-R(".997").cos())+R(".064"), 0, "1.25")
test("upper support after root", (R(".60")-root_end).cos(), None, ".88")
test("upper support vs lower", R("1.25")*R(".60").cos()-R(".105")*R(".60").sin(), None, 1)
positive("lower support vs upper or tail",
         R("1.08").sin()-(R("1.25")*R("1.08").cos()+R(".171")*R("1.08").sin()))
positive("central top", pi/3-(pi/2-R(".60")))
positive("central bottom min", R("1.06")-pi/3)
positive("central bottom max", 2*pi/3-R("1.82"))
positive("ordinary and special short projections", pi/6-R(".508"))
test("single circle ratio", R(".754").sin()/R(".754"), ".90")


def average(pair, ang):
    x, y = pair
    return ((x-ang).sin()-(y-ang).sin())/(x-y)


def initial_loss(tag, pair, ang):
    # Integral of k-cos(A-ang) from ang+pi/6 to the starting angle.
    d = pair[0]-ang
    positive(tag+" loss range", d-pi/6)
    return k*(d-pi/6)-d.sin()+R(".5")


B = R(".60")
test("C .60 initial", (C[0]-B).cos(), ".885")
test("C .60 full", average(C, B), ".885")
positive("VL .60 full", average(V, B)-k)
test("VL .60 prefix loss per h", initial_loss("VL .60", V, B)/a, 0, ".002")
positive("S .60 covers VL", ((R(".33").cos()-k)*R(".0435")-R(".002")*R(".0372")))
B = R(".68")
test("VL .68 initial", (V[0]-B).cos(), ".87")
test("VL .68 full", average(V, B), ".87")
B = R(".15")
test("C .15 final", (C[1]-B).cos(), ".867")
test("C .15 full", average(C, B), ".867")
positive("L .15 loses throughout", R(".87")-B-pi/6)
for name, pair in [("C", C), ("VL", V)]:
    positive(name+" .15 terminal derivative", pair[1]-B+pi/6)
test("C .15 prefix loss per radius", initial_loss("C .15", C, B), 0, ".031")
test("VL .15 prefix loss per h", initial_loss("VL .15", V, B)/a, 0, ".123")
test("LC .15 prefix loss per h", R(".395")*k-R(".263")+R(".031")*R("1.263"), 0, ".120")
test("S .15 gain per h", R(".0435")*(R(".19").cos()-k), ".0050")
test("payment at next width", R(".123")*R(".0372"), 0, ".0050")
test("L transverse upper", (R("1.10")-pi/4).sin(), 0, ".311")
for name, (top, bot), bound in [("C", C, "-.57"), ("VL", V, "0")]:
    test(name+" transverse integral", (bot-pi/4).cos()-(top-pi/4).cos(), None, bound)
positive("transverse pair 0", R(".57")*R(".590")-R(".311")*R(".89"))
positive("transverse pair later", R(".57")*R("1.260")-R(".311")*R(".395"))

payload = json.dumps(out, indent=2, sort_keys=True)+"\n"
if sys.argv[1:] == ["--record"]:
    with FILE.open("x", encoding="ascii") as f:
        f.write(payload)
else:
    require(sys.argv[1:] == [], "usage: python3 -B certify.py [--record]")
    require(FILE.read_text(encoding="ascii") == payload, "certificate replay mismatch")
print("PASS", flint.__version__, len(out["flows"])*N, "full steps,",
      len(out["checks"]), "strict ball checks")
