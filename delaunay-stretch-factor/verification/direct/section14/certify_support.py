"""Interval certificate for the constants and the last three statements of
Lemma 14.4 of proof_direct.pdf.

Run python3 -B certify_support.py. Requires python-flint.
All inputs are rational numbers in this file.
"""
from fractions import Fraction
from flint import arb, fmpq, ctx

ctx.prec = 192


def rat(s):
    q = Fraction(s)
    return arb(fmpq(q.numerator, q.denominator))


def need(test, *where):
    if not test:
        raise ArithmeticError(*where)


def check_finite(*balls):
    for b in balls:
        need(b.is_finite(), "nonfinite", b)


def closed(lo, hi, n):
    need(lo < hi and n > 0, "grid", lo, hi, n)
    for i in range(n):
        yield lo + (hi - lo) * (i + UNIT) / n


UNIT = arb(0).union(arb(1))
ERR = (2 * UNIT - 1) * rat("1e-11")
U = rat("1.59349860184618").union(rat("1.59349860184619"))
s0 = rat(".87683692369486865") + ERR
p = rat("-.28390762454509216") + ERR
s = rat(".65354083008355601") + ERR
t = rat(".029354059313043454") + ERR
q = -p - s - t
dlo, dhi = rat(".7390851332151605"), rat(".7390851332151607")
need(dlo.cos() > dlo and dhi.cos() < dhi, "D")
D, a0 = dlo.union(dhi), arb.pi() / 2
N_PHASE = 16384
N_GRID = 1024


def field(z, y):
    si, co = z.sin(), z.cos()
    w = 1 - y*y
    b = 1 - U*(y*co + si)
    den = 1 + 2*y*y - U*(3*y*co + w*si)
    need(den < -rat(".25"), "denominator", z, y, den)
    G = w*b/den
    Gz = (w*U*(y*si-co) - G*U*(3*y*si-w*co))/den
    Gy = (-2*y*b-w*U*co - G*(4*y-U*(3*co-2*y*si)))/den
    check_finite(G, Gz, Gy)
    return G, Gz, Gy


def jets(z, y):
    need(y > rat(".55") and y < rat(".89"), "state", y)
    c = (1-y*y).sqrt()
    si, co = z.sin(), z.cos()
    need(c > 0 and co > 0, "jet denominator")
    fp = (U*co + U*y*(1-y*y)*si - y)/(c**3)
    f = (1-U*y*co)/c + U*c*si + y*fp
    fpp = (fp-U*(y*si/c+c*co))/y
    check_finite(f, fp, fpp)
    return f, fp, fpp


rD = jets(-D, s0)[1]/(U*D)


def span(L):
    u = L/2
    need(u > 0 and u.cos() > u, "span", L)
    e = (u/u.cos()).asin()-u
    b = L+e
    S, T = b.sin(), e.sin()
    cb, ce = b.cos(), e.cos()
    need(e > 0 and b < a0 and S > 0 and T > 0 and cb > 0 and ce > 0,
         "span denominator", L, e, b)
    return S, T, cb, ce


def constants():
    need(-D < q and q < p and p < -D+rat(".456"), "phase order")
    need(s+t > rat(".682") and D-p < rat("1.024") and s+t < D-p,
         "phase overlap")
    need(0 < rD, "rho(-D)", rD)


def regular_grids(count):
    c = (1-s*s).sqrt()
    need(c > 0, "s cosine")
    for z in closed(p, D, N_GRID):
        Fy = (s-U*z.cos()-U*s*(1-s*s)*z.sin())/c**3
        B = (2+U*z.sin())*s*s-3*U*z.cos()*s+1-U*z.sin()
        need(Fy+U*z.cos() < 0 and B < 0, "support", z, Fy, B)
        count["support"] += 1

    for L in closed(rat(".682"), rat("1.024"), N_GRID):
        S, T, cb, ce = span(L)
        dlog = ((1-cb)*ce/T - (1+ce)*cb/S)/(cb+ce)
        need(dlog > 2, "log ratio", L, dlog)
        count["ratio"] += 1


def phases(count):
    h = rat(".456")/N_PHASE
    Y = s0
    for i in range(N_PHASE):
        zi = -D+i*h
        z = zi+UNIT*h
        y = Y+(2*UNIT-1)*h
        G, Gz, Gy = field(z, y)
        need(-1 < G and G < 0, "speed", i, G)
        f, fp, fpp = jets(z, y)
        if not z > q:
            S, T, _, _ = span(-p-z)
            need(fp-U*z.cos()+2*U*T/S < 0, "left phase sign", z, y)
            count["left_phase"] += 1
        m = Y.mid()
        Y = m+h*field(zi, m)[0]+(1+h*Gy)*(Y-m)+(h*h/2)*(Gz+Gy*G)
        check_finite(Y)
        count["phase"] += 1


if __name__ == "__main__":
    counts = dict(support=0, ratio=0, phase=0, left_phase=0)
    constants()
    regular_grids(counts)
    phases(counts)
    need(counts["support"] == counts["ratio"] == N_GRID
         and counts["phase"] == N_PHASE and counts["left_phase"] > 0,
         "counts", counts)
    print("PASS", counts)
