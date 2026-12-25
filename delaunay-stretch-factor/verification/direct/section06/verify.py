"""Exact certificate for the polynomial inequalities of Lemma 6.2 of proof_direct.pdf.

Run python3 -B verify.py. Uses the standard library only.
The program constructs the closed covers and compares them with cover.txt.
With --emit it prints the covers instead.
"""
import argparse
from functools import cache
from itertools import product
from math import comb, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
M = 10**6
L = 109*M
LIMIT = 5


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def coefficients():
    data = tuple(map(int, (HERE / "coefficients.txt").read_text("ascii").split()))
    require(len(data) == 164 and data[0] == M, "wrong input length or c0")
    return data


# Integer polynomials in (t,k,x), later (t,k,xi). A dictionary key
# gives a monomial's three exponents. Keep only nonzero coefficients.
def constant(n):
    return {(0, 0, 0): n} if n else {}


def add(*terms):
    out = {}
    for f in terms:
        for e, v in f.items():
            out[e] = out.get(e, 0) + v
    return {e: v for e, v in out.items() if v}


def mul(*terms):
    f = constant(1)
    for other in terms:
        g = constant(other) if isinstance(other, int) else other
        out = {}
        for (a, b, c), u in f.items():
            for (i, j, h), v in g.items():
                e = a+i, b+j, c+h
                out[e] = out.get(e, 0) + u*v
        f = {e: v for e, v in out.items() if v}
    return f


def diff(f, axis):
    result = {}
    for e, v in f.items():
        if e[axis] != 0:
            d = list(e)
            d[axis] -= 1
            result[tuple(d)] = v*e[axis]
    return result


def divide_by_t(f):
    require(all(a >= 1 for a, b, c in f), "nonzero remainder mod t")
    return {(a-1, b, c): v for (a, b, c), v in f.items()}


one = constant(1)
t = {(1, 0, 0): 1}
k = {(0, 1, 0): 1}
x = {(0, 0, 1): 1}
G = add(mul(100, k), mul(-45, k, t, t))  # 109 g


def tests(data):
    # P0=M P and Q0=M Q(t,k,2x-1).
    Bt = [mul(comb(7, i), *([t]*i), *([add(one, mul(-1, t))]*(7-i)))
          for i in range(8)]
    K = [mul(*([k]*j)) for j in range(7)]
    Y = [mul(*([add(mul(2, x), constant(-1))]*m)) for m in range(6)]
    ij = list(product(range(1, 8), (0, 2, 4, 6)))
    ijm = [(i, j, m) for i, j, m in product(range(1, 8), range(7), range(6))
           if (j+m) % 2 == 0 and (i != 7 or j % 2 == 1)]
    require((len(ij), len(ijm)) == (28, 135), "basis sizes")
    require(data[0]*109 % 100 == 0, "inexact scaling")
    P0 = add(mul(data[0]*109//100, Bt[0]),
             *(mul(c, Bt[i], K[j])
               for c, (i, j) in zip(data[1:29], ij, strict=True)))
    Q0 = add(*(mul(c, Bt[i], K[j], Y[m])
               for c, (i, j, m) in zip(data[29:], ijm, strict=True)))
    rc = add(one, mul(-1, x))
    A = add(mul(L, k), mul(add(one, mul(-1, t)), add(constant(109), mul(-1, G)), P0),
            mul(109, rc, Q0))  # L a
    require({e: v for e, v in A.items() if e[0] == 0} == constant(L*109//100)
            and L*109 % 100 == 0, "a(0,k,x) identity")
    At, Ak, Ax = (diff(A, i) for i in range(3))
    Ck, Cx = divide_by_t(Ak), divide_by_t(Ax)
    S2, D2 = add(one, mul(t, t)), add(one, mul(-1, t, t))
    u0 = add(A, mul(x, Ax))
    v2 = add(mul(-1, S2, At), mul(add(S2, mul(k, D2)), Ck), mul(x, D2, Cx))
    w2 = add(mul(L, S2), mul(-1, D2, A),
             mul(x, add(mul(-1, t, S2, At), mul(add(mul(k, D2), mul(-1, S2)), Ak),
                        mul(-1, D2, rc, Ax))))
    d = mul(t, rc)
    return [
        ("P", [P0]), ("-at", [mul(-1, At)]), ("ak/t", [Ck]),
        ("1-xak", [add(constant(L), mul(-1, x, Ak))]),
        ("fixed", [mul(2, u0), v2, constant(2*L)]),
        ("moving", [mul(2, d, u0), w2, mul(2*L, d)]),
    ]


def substitute(group):
    # x = xi (109+G)/218. Multiply every component by 218**H.
    H = max(e[2] for f in group for e in f)
    factor = add(constant(109), G)
    powers = [mul(218**(H-h), *([factor]*h)) for h in range(H+1)]
    return [add(*(mul({e: v for e, v in f.items() if e[2] == h}, powers[h])
                  for h in range(H+1))) for f in group]


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


@cache
def matrix(n, mode):
    # Unnormalized Bernstein basis u**p (1-u)**(n-p).
    # Rows are indexed by output p, columns by input i.
    def entry(p, i):
        if mode == "unit":
            return choose(n-i, p-i)
        if mode == "signed":
            return sum((-1)**(i-j)*comb(i, j)*choose(n-i, p-j) for j in range(i+1))
        if mode == "left":
            return (2**(n-p))*choose(n-i, p-i)
        if mode == "right":
            return (2**p)*choose(i, p)
        raise ValueError(mode)
    return [[(i, v) for i in range(n+1) if (v := entry(p, i)) != 0]
            for p in range(n+1)]


def transform(data, shape, axis, mode):
    # Row-major array (t,z,xi,component), last index fastest.
    step = prod(shape[axis+1:])
    width = step*shape[axis]
    rows = matrix(shape[axis]-1, mode)
    require(len(data) == prod(shape), "array size")
    return [sum(v*data[start+i*step+offset] for i, v in row)
            for start in range(0, len(data), width)
            for row in rows for offset in range(step)]


def root(group):
    deg = tuple(max(e[i] for f in group for e in f) for i in range(3))
    shape = tuple(d+1 for d in deg) + (len(group),)
    data = [f.get(e, 0) for e in product(*map(range, shape[:3])) for f in group]
    require(all(type(v) is int for v in data), "noninteger coefficient")
    for axis, mode in enumerate(("unit", "signed", "unit")):
        data = transform(data, shape, axis, mode)
    return shape, data


def good(data, shape):
    require(len(data) == prod(shape), "incomplete box")
    if shape[3] == 1:
        return min(data) > 0
    require(shape[3] == 3, "wrong component count")
    for i in range(0, len(data), 3):
        a, b, c = data[i:i+3]
        if c < 0 or 64*(a*a + max(0, b)**2) > 169*c*c:
            return False
    return True


def octants(data, shape, axis=0):
    if axis == 3:
        yield data
    else:
        for mode in ("left", "right"):
            yield from octants(transform(data, shape, axis, mode), shape, axis+1)


def visit(name, shape, data, path=""):
    if good(data, shape):
        return ".", len(path)
    require(len(path) < LIMIT, f"{name} uncovered at octant path {path}")
    kids = [visit(name, shape, child, path+str(j))
            for j, child in enumerate(octants(data, shape))]
    require(len(kids) == 8, "missing octant")
    return "+" + "".join(s for s, _ in kids), max(d for _, d in kids)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    lines = []
    for name, group in tests(coefficients()):
        shape, data = root(substitute(group))
        tree, depth = visit(name, shape, data)
        leaves = tree.count(".")
        require(leaves == 1+7*tree.count("+"), "inconsistent tree")
        lines.append(f"{name} {tree}\n")
        if not args.emit:
            print(name, "degree", tuple(x-1 for x in shape[:3]),
                  "leaves", leaves, "depth", depth, flush=True)
    result = "".join(lines)
    require(len(lines) == 6, "missing test")
    if args.emit:
        print(result, end="")
    else:
        require(result.encode("ascii") == (HERE / "cover.txt").read_bytes(),
                "cover mismatch")
        print("PASS")


if __name__ == "__main__":
    main()
