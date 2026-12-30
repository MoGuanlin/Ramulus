"""Proposition 4.3: the function Lambda_C near the point of contact, for all C in the interval I, and
the solution (C, x, s) of Lambda = Lambda_r = Lambda_s = 0."""
from flint import arb_mat

from functions import *

RAD = dec('0.008')
R0, S0 = dec('1.28688870224'), dec('0.71225316590')
START = [dec('1.59349860184618147620'), dec('1.28688870224983721'), dec('0.71225316590')]


def kappas(s):
    """kappa, kappa', kappa'' and eta, eta', eta'' at s > 0."""
    e = eta(s)
    ss, cs, se, ce = s.sin(), s.cos(), e.sin(), e.cos()
    e1 = (1 - cs)/(1 + ce)
    e2 = (ss + se*sq(e1))/(1 + ce)
    k1 = ss*ce*e1 - cs*se
    return (se/ss, k1/sq(ss), (sq(ss)*(se*(1 - sq(e1)) + ce*e2) - 2*k1*cs)/ss**3), (e, e1, e2)


def value(C, r, s, v, w):
    """Lambda, Lambda_r, Lambda_s from (V, V') at r and at y."""
    (k, k1, _), (e, e1, _) = kappas(s)
    y = PI - r - s + e
    g, g1 = 1 - C*y.cos() + w[0], C*y.sin() + w[1]
    return [v[0] - k*g, v[1] + k*g1, -k1*g + k*g1*(1 - e1)]


def jacobian(sol, box):
    """The derivatives of the three functions with respect to C, r, s."""
    C, r, s = box
    (k, k1, k2), (e, e1, e2) = kappas(s)
    y = PI - r - s + e
    v2 = sol(r, (4,))[0]
    w, w1, w2 = sol(y, (2, 3, 4))
    g, g1, g2 = 1 - C*y.cos() + w, C*y.sin() + w1, C*y.cos() + w2
    (vc, v1c), (wc, w1c) = sol.by_C(r), sol.by_C(y)
    gc, g1c = -y.cos() + wc, y.sin() + w1c
    q = 1 - e1
    rr, rs = v2 - k*g2, k1*g1 - k*g2*q
    ss = -k2*g + 2*k1*g1*q - k*g2*q*q - k*g1*e2
    v1 = sol(r, (3,))[0]
    return [[vc - k*gc, v1 + k*g1, -k1*g + k*g1*q],
            [v1c + k*g1c, rr, rs],
            [-k1*gc + k*g1c*q, rs, ss]]


def krawczyk(sol, box, m, res):
    """The image m - Y f(m) + (1 - Y J(box)) (box - m), and whether Y is regular."""
    J = arb_mat(jacobian(sol, box))
    Y = arb_mat([[arb(J[i, j].mid()) for j in range(3)] for i in range(3)]).inv()
    Y = arb_mat([[arb(Y[i, j].mid()) for j in range(3)] for i in range(3)])
    E = arb_mat([[arb(int(i == j)) for j in range(3)] for i in range(3)]) - Y*J
    h = arb_mat([[a - b] for a, b in zip(box, m)])
    z = arb_mat([[a] for a in m]) - Y*arb_mat([[a] for a in res]) + E*h
    det = Y.det()
    return [z[i, 0] for i in range(3)], bool(det > 0 or det < 0)


def inside(a, b): return a.lower() > b.lower() and a.upper() < b.upper()


def solve(sol):
    """Balls for C, x_*, s_*; sol is the solution for all C in I."""
    m = [arb(a.mid()) for a in START]
    mid = Solution(m[0])
    for _ in range(4):                                     # an approximate zero for this C
        J = jacobian(mid, m)
        y = PI - m[1] - m[2] + eta(m[2])
        f = value(m[0], m[1], m[2], mid(m[1], (2, 3)), mid(y, (2, 3)))
        a, b, d = J[1][1], J[1][2], J[2][2]
        det = a*d - b*b
        m = [m[0], arb((m[1] - (d*f[1] - b*f[2])/det).mid()), arb((m[2] - (a*f[2] - b*f[1])/det).mid())]
    y = PI - m[1] - m[2] + eta(m[2])
    res = value(m[0], m[1], m[2], mid(m[1], (2, 3)), mid(y, (2, 3)))
    box = [arb(a.mid(), arb(10)**-e) for a, e in zip(m, (16, 13, 13))]
    out, regular = krawczyk(sol, box, m, res)
    ok = regular and all(inside(a, b) for a, b in zip(out, box)) and inside(box[0], I)
    ok = ok and inside(out[1], arb(R0.mid(), RAD)) and inside(out[2], arb(S0.mid(), RAD))
    return ok, out


def convex(sol, floor_):
    """A test for a box in (r, s): the derivative of Lambda with respect to C is greater than 1, and all
    eigenvalues of the Hessian are greater than floor_, for all C in I."""
    def test(box):
        J = jacobian(sol, [I, *box])
        a, b, d = J[1][1] - floor_, J[1][2], J[2][2] - floor_
        return J[0][0] > 1 and a > 0 and a*d - b*b > 0
    return test
