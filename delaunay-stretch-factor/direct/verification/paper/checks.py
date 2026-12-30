"""The inequalities of Sections 4 to 6 in at most three variables, for C between C_LO and C_HI."""
from contact import R0, S0, RAD
from functions import *

fn = None                                      # the Functions, set by verify.py


def outside(a, bound):
    """|a| > bound on the whole box; such boxes do not meet the domain |a| <= sin(phi)."""
    return abs(a).lower() > bound.upper()


# -- Section 4 ----------------------------------------------------------------------------------------
def lam(r, s):
    return fn.V(r) - kappa(s)*fn.G(PI - r - s + eta(s))


def switch_small(box):
    """Lambda > 0 for 0 <= r <= R, 0 <= s <= T outside the square B."""
    r, s = box
    if abs(r - R0) < RAD and abs(s - S0) < RAD:
        return True
    if s > SMALL:
        return positive(lam, box)
    return lam(r, s) > 0


def switch_medium(box):
    """Lambda >= 0 for r, s in [T, F]: the argument of G is less than T, or Lambda > 0."""
    r, s = box
    return PI - r - s + eta(s) < T or positive(lam, box)


# -- Section 5 ----------------------------------------------------------------------------------------
def on_pieces(f, box):
    """f > 0 on the parts of the box with r = box[0] in [T, R] and in [R, F]."""
    return all(positive(f, [z, *box[1:]]) for i, z in fn.split(box[0]) if i in (1, 2))


def xi_first(box):
    """Xi_t(r,T) > 0 or its derivative with respect to r is positive, on [r_1, F]."""
    if on_pieces(lambda r: fn.Xi_t(r, T, T), box):
        return True
    ok = True
    for i, z in fn.split(box[0]):
        if i in (1, 2):
            k_rr = fn.C*sin(z + T) + 2*A0*fn.V2_(i, z)
            ok = ok and fn.C*T.cos()*z.sin() - A0*fn.k_r(z, T) - (2*T).cos()*k_rr > 0
    return ok


SHORT = num(4, 100)


def xi_short(box):
    """Xi_tt(r, d(r)+e) > 0 for r in [T, F], 0 <= e <= 0.04."""
    def f(r, e):
        d = fn.d(r)
        return fn.Xi_tt(r, d + e, d)
    return on_pieces(f, box)


def xi_long(box):
    """Xi(r, d(r)+e) > 0 for r in [T, F], e >= 0.04, d(r)+e <= pi - b."""
    r, e = box
    if fn.d(r) + e > PI - fn.b:
        return True

    def f(r, e):
        d = fn.d(r)
        return fn.Xi(r, d + e, d)
    return on_pieces(f, box)


def medium_a(box):
    k = PI/2 - T + A0 - fn.C*(F + T).sin()                   # k(F, T), since V(F) = 0
    q = -fn.C*(F + T).cos() + 2*A0*fn.curv*(F - fn.R)        # its derivative from the inside

    def f(t):
        xi = fn.C*sin(F + A0 - sin(t)) - sin(t) + (t - PI/2 + k)*cos(t) - q*sin(t)*cos(t)
        return xi + sin(t)*cos(t)*(q - fn.C)
    return positive(f, box)


def medium_b(box):
    """One of the two conditions fails or the inequality holds."""
    if outside(box[2], sin(box[1])):
        return True
    C, b = fn.C, fn.b
    v = C*T.cos() - 1
    v1 = fn.sol(T, (3,))[0]
    k = PI/2 - b + b.sin() - C*(T + b).sin() + 2*b.sin()*v
    q = -C*(T + b).cos() + 2*b.sin()*v1

    def parts(t, p, a):
        h, th = cos(p)*cos(t) + a*sin(t), p + sin(t) - T - b.sin()
        return h, th

    def first(t, p, a):
        h, th = parts(t, p, a)
        return fn.M(p, t, a) - k + C*h*sin(th)

    def second(t, p, a):
        h, th = parts(t, p, a)
        return -q - C*h*cos(th)

    def value(t, p, a):
        h, th = parts(t, p, a)
        xi = C*sin(T + b.sin() - sin(t)) - sin(t) + (t - PI/2 + k)*cos(t) - q*sin(t)*cos(t)
        return xi + 2*C*sq(sin(th/2))*sin(p) + sin(t)*cos(t)*(q + C*h*cos(th))
    return positive(value, box) or positive(second, box) or positive(first, box)


def medium_c(box):
    p, a, r = box
    if outside(a, sin(p)):
        return True
    b = fn.b

    def f(p, a, r):
        d = fn.d(r)
        h = cos(p)*b.cos() + a*b.sin()
        return fn.k(r, d) - fn.C*h*sin(p + b.sin() - r - sin(d)) - fn.M(p, b, a)
    return positive(f, box)


def medium_d(box):
    if outside(box[2], sin(box[1])):
        return True

    def f(t, p, a):
        st, ct, sp, cp = sin(t), cos(t), sin(p), cos(p)
        return (fn.C*(sq(ct)*cp + st*sp) - 1 + ct*poly(p, a) - st*ct*poly_phi(p, a)
                + (st*cp - sq(ct)*sp - a*ct)*poly_a(p, a))
    return positive(f, box)


# -- Section 6 ----------------------------------------------------------------------------------------
def D(A, r):
    return 1 - fn.C*cos(r) + 2*kappa(A)*fn.G(PI - r - A + eta(A))


def pairs(box):
    """For A + A' >= pi one of the numbers r = j T/100, j = 65, ..., 100, has D_A(r) + D_A'(r) < 0."""
    A, B = box
    if A > B or A + B < PI:                                # the condition is symmetric
        return True
    a, b = arb(A.mid()), arb(B.mid())
    j = min(range(65, 101), key=lambda j: float(D(a, j*T/100) + D(b, j*T/100)))
    return any(positive(lambda A, B: -(D(A, i*T/100) + D(B, i*T/100)), box)
               for i in (j, j - 1, j + 1) if 65 <= i <= 100)


def unique(box):
    """V''(y) sin(y+e) - V'(y) cos(y+e) > -C/2 sin eta(T) for y in [T, F], e in [eta(T), T]."""
    e = box[1]
    low = fn.C/2*eta(T).sin()
    ok = True
    for i, z in fn.split(box[0]):
        if i == 1:
            ok = ok and fn.V2_(1, z)*(z + e).sin() - fn.V1_(1, z)*(z + e).cos() > -low
        if i == 2:
            ok = ok and positive(lambda y, e: fn.curv*sin(y + e) - fn.curv*(y - fn.R)*cos(y + e) + low, [z, e])
    return ok


def tasks():
    """(name, test, first boxes)"""
    b = fn.b
    lo = lambda a: arb(a).lower()                           # the ends of the ranges are balls
    up = lambda a: arb(a).upper()
    p, a = (0, up(PI), 8), (-1, 1, 8)
    TF = (lo(T), up(F))
    return [
        ('Proposition 4.6, s <= T', switch_small, grid((0, up(fn.R), 16), (0, up(T), 8))),
        ('Proposition 4.6, T <= s <= F', switch_medium, grid((*TF, 8), (*TF, 8))),
        ('Lemma 5.6, Xi_t at t = T', xi_first, grid((lo(fn.r1), up(F), 16))),
        ('Lemma 5.6, Xi_tt', xi_short, grid((*TF, 32), (0, SHORT, 1))),
        ('Lemma 5.6, Xi', xi_long, grid((*TF, 16), (SHORT, up(PI - b - T), 8))),
        ('Proposition 5.7 (a)', medium_a, grid((lo(T), up(PI/2), 8))),
        ('Proposition 5.7 (b)', medium_b, grid((lo(PI/2), up(PI - b), 4), p, a)),
        ('Proposition 5.7 (c)', medium_c, grid(p, a, (*TF, 8))),
        ('Proposition 5.7 (d)', medium_d, grid((lo(b), up(PI/2), 4), p, a)),
        ('Lemma 6.1, (6.7)', pairs, grid((*TF, 8), (*TF, 8))),
        ('Lemma 6.4, (6.11)', unique, grid((*TF, 16), (lo(eta(T)), up(T), 4))),
    ]
