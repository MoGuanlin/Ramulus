"""Exact certificate for the signs of the eight polynomials of Lemma 5.6 of
proof_direct.pdf.

Run python3 -B verify.py. Requires SymPy.
The program constructs the eight trees and compares them with cover.txt.
With --emit it prints the trees instead.
"""

from functools import cache
from math import comb
from pathlib import Path
import sys

from sympy import Poly, QQ, Rational, ZZ, symbols


C = (
    (939, 5939, 10939, 15939, 20939),
    (904, 5668, 10471, 15021, 19772),
    (1556, 5965, 8766, 13820, 16706),
    (731, 2819, 8424, 7882, 12282),
    (3027, 7637, 8220, 7921, 9206),
    (2253, 4380, 7602, 5469, 7618),
    (3577, 2437, 5764, -3176, 4711),
)
U = Rational(891, 500)
LIMIT = 6


def polynomials():
    t, k = symbols("t k")

    def poly(f):
        return Poly(f, t, k, domain=QQ)

    def basis(n, i, x):
        return comb(n, i) * x**i * (1 - x)**(n - i)

    T, K = poly(t), poly(k)
    z = (1 + k) / 2
    P = poly(sum(Rational(C[i][j], 10000) * basis(6, i, t) * basis(4, j, z)
                 for i in range(7) for j in range(5)))
    Q = poly(P.as_expr().subs(k, -k))
    a = K - (1 - T) * P
    if a.eval(t, 0).as_expr() != Rational(-10939, 10000):
        raise ArithmeticError("incorrect constant at t=0")
    B = a.diff(k).exquo(T)
    if T * B != a.diff(k):
        raise ArithmeticError("inexact t cancellation")
    S = poly((1 + t**2) / 2)
    D = poly((1 - t**2) / 2)
    V = S * a.diff(t)
    M = P + Q * (1 - T * B)
    E = poly(U**2) - a**2
    L = V + (S - K * D) * B
    W = S + D * a
    H = P * W + Q * (W + T * (V - (S + K * D) * B))
    return [
        ("P", [P]),
        ("V", [V]),
        ("B1", [B]),
        ("M", [M]),
        ("E", [E]),
        ("first", [E - L**2]),
        ("outer", [-W, T**2 * E - W**2]),
        ("switch", [-H, T**2 * P**2 * E - H**2]),
    ]


def integer_matrix(f):
    # Matrix index pair = exponent pair in ascending powers of (t,k).
    den, g = f.clear_denoms(convert=True)
    if den <= 0 or g.is_zero or g.domain != ZZ or g.as_expr() != (den * f).as_expr():
        raise ArithmeticError("invalid denominator clearing")
    m, n = map(int, g.degree_list())
    return [[int(g.nth(a, b)) for b in range(n + 1)] for a in range(m + 1)]


@cache
def transform(m, left, right, N):
    # Column a gives the coefficients (in increasing powers of u) of
    # N^(m-a) (left+right*u)^a (1+u)^(m-a).
    rows = []
    for p in range(m + 1):
        row = []
        for a in range(m + 1):
            value = sum(comb(a, r) * left**(a-r) * right**r * comb(m-a, p-r)
                        for r in range(max(0, p-(m-a)), min(a, p)+1))
            row.append(N**(m-a) * value)
        rows.append(row)
    return rows


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def positive(coeff, N, i, j):
    # Whole closed box [i/N,(i+1)/N] x [(2*j-N)/N,(2*j+2-N)/N].
    m, n = len(coeff) - 1, len(coeff[0]) - 1
    X = transform(m, i, i+1, N)
    Y = transform(n, 2*j-N, 2*j+2-N, N)
    columns = list(zip(*coeff, strict=True))
    for x in X:
        row = [dot(x, column) for column in columns]
        for y in Y:
            if dot(row, y) <= 0:
                return False
    return True


def cover(name, fs):
    matrices = [integer_matrix(f) for f in fs]
    counts = [0] * len(fs)
    depth = 0

    def visit(d, i, j):
        nonlocal depth
        N = 2**d
        for index, coeff in enumerate(matrices):
            if positive(coeff, N, i, j):
                counts[index] += 1
                depth = max(depth, d)
                return "AB"[index]
        if d == LIMIT:
            raise ArithmeticError(f"unproved box for {name}: d={d}, i={i}, j={j}")
        return "+" + "".join(visit(d+1, 2*i+di, 2*j+dj)
                             for di in (0, 1) for dj in (0, 1))

    tree = visit(0, 0, 0)
    if 3 * tree.count("+") + 1 != sum(counts):
        raise ArithmeticError("incomplete tree")
    degrees = [tuple(f.degree_list()) for f in fs]
    return tree, f"{name:7} degrees={degrees}  leaves={counts}  depth={depth}"


def main():
    if sys.argv[1:] not in ([], ["--emit"]):
        raise SystemExit("usage: python3 verify.py [--emit]")
    lines, stats = [], []
    for name, fs in polynomials():
        tree, info = cover(name, fs)
        lines.append(name + " " + tree + "\n")
        stats.append(info)
    result = "".join(lines)
    if sys.argv[1:]:
        print(result, end="")
        return
    if result != Path(__file__).with_name("cover.txt").read_text(encoding="ascii"):
        raise ArithmeticError("different cover.txt")
    print(*stats, "PASS", sep="\n")


if __name__ == "__main__":
    main()
