"""Exact certificate for the polynomial inequalities of Lemma 7.2 of proof_direct.pdf.

Run python3 -B verify.py. Requires python-flint.
The program constructs the five trees and compares them with cover.txt.
With --emit it prints the trees instead. Progress goes to stderr.
"""
import argparse
import sys
from functools import cache
from itertools import product
from math import comb, lcm, prod
from pathlib import Path

from flint import fmpq as Q, fmpq_mpoly_ctx, fmpz_mat

HERE = Path(__file__).resolve().parent
CONTEXT = fmpq_mpoly_ctx.get(("t", "k", "z"))
t, k, z = CONTEXT.gens()
one = CONTEXT.constant(1)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def chebyshev(y, n):
    row = [one, y]
    while len(row) <= n:
        row.append(2 * y * row[-1] - row[-2])
    return row


def reading(numbers):
    # In J and E, z temporarily stands for x. In G, z is already z.
    B = chebyshev(2*t - 1, 9)
    C = chebyshev(k, 10)
    D = chebyshev(2*z - 1, 7)
    pp = [(i, j) for i in range(10) for j in range(0, 11, 2)]
    jj = [(j, m) for j in range(1, 10, 2) for m in range(1, 8, 2)]
    ee = [(i, j, m) for i in range(10) for j in range(11)
          for m in range(j % 2, 8, 2) if i+j+m <= 24]
    gg = [(i, j, m) for i in range(9) for j in range(10)
          for m in range((i+j) % 2, 7, 2) if i+j+m <= 21]
    require(list(map(len, (pp, jj, ee, gg))) == [60, 20, 438, 312], "block sizes")
    require(len(numbers) == 830, "coefficient count")
    c = [Q(a, 10**10) for a in numbers]
    P = sum(c[h] * B[i] * C[j] for h, (i, j) in enumerate(pp))
    J = sum(c[h] * C[j] * D[m] for h, (j, m) in enumerate(jj, 60))
    E = sum(c[h] * B[i] * C[j] * D[m] for h, (i, j, m) in enumerate(ee, 80))
    G = sum(c[h] * B[i] * C[j] * D[m] for h, (i, j, m) in enumerate(gg, 518))
    require(P.compose(t, -k, z) == P, "P parity")
    require(J.compose(t, -k, z) == -J, "join parity")
    common = J + (1-t)*E
    require(common.compose(t, -k, 1-z) == common, "reversal parity")
    w0 = Q(27, 25)
    g = k*(100-43*t**2)/108
    R = (1+g)/2
    x = R*z
    A = (k + (1-t)*(1-g)*(w0 + t*P) + t*(1-x)*common.compose(t, k, x)
         + t*(1-t)*(1-z)*G)
    F = x*A
    require(A.subs({0: 0}) == w0, "A at zero")
    require(F.compose(t, k, one) == k + F.compose(t, -k, one), "switch")
    require(F.compose(one, k, z) == (x*(k + (1-x)*J.compose(t, k, x))).compose(one, k, z),
            "join")
    return A, R


def quotient(p, q):
    result = p / q
    require(result*q == p, "nonexact quotient")
    return result


def tests(numbers):
    A, R = reading(numbers)
    x = R*z
    F = x*A
    # F(t,k,z) = f(t,k,Rz). Compute the physical partials of f.
    u = quotient(F.derivative(2), R)
    ft = F.derivative(0) - z*R.derivative(0)*u
    fk = F.derivative(1) - z*R.derivative(1)*u
    T = quotient(ft, z)
    V = quotient(fk, t*z)
    S, delta = (1+t*t)/2, (1-t*t)/2
    d = t*(1-x)
    L = -delta*F - t*S*ft + k*delta*fk
    vR = quotient(L + S*fk + x*delta*u, t*z)
    W = L + S*(1-fk) - (1-x)*delta*u

    # Check also against the fixed-x partials of a.
    Az = A.derivative(2)
    K = R*A.derivative(1) - z*R.derivative(1)*Az
    require(u == A + z*Az, "radial derivative")
    require(T == R*A.derivative(0) - z*R.derivative(0)*Az, "t derivative")
    require(t*V == K and z*K == fk, "k derivative")
    require(vR == -S*T + (S+k*delta)*V + x*delta*quotient(Az, t), "fixed endpoint")
    require(W == S-delta*A + z*(-t*S*T + (k*delta-S)*K - delta*(1-x)*Az),
            "moving endpoint")
    require(W.subs({0: 0}) == Q(-1, 25), "W at zero")
    for v, jump in [(Q(1, 4), Q(14107651857, 160000000000)),
                    (Q(2, 5), Q(-369544956823179, 7629394531250000))]:
        require(2*u(v, Q(0), Q(1)) == jump, "slope jump")

    return [("angle", [-T]), ("label", [V]), ("complement", [1-fk]),
            ("fixed", [R*u, vR, R]), ("moving", [d*u, W, d])]


@cache
def matrix(n, operation):
    # Normalized Bernstein basis. Row p is the new index, column i the old.
    ran = range(n+1)
    if operation == "power":
        D = lcm(*(comb(n, i) for i in ran))
        rows = [[comb(p, i)*(D//comb(n, i)) for i in ran] for p in ran]
    elif operation == "left":
        rows = [[2**(n-p)*comb(p, i) for i in ran] for p in ran]
    elif operation == "right":
        rows = [[2**p*comb(n-p, n-i) for i in ran] for p in ran]
    else:
        raise ValueError(operation)
    return fmpz_mat(rows)


def turn(deg, arrays, operation):
    # Operate on the first index and cyclically move that index to the end.
    size = prod(n+1 for n in deg)
    rows = deg[0]+1
    M = matrix(deg[0], operation)
    out = []
    for data in arrays:
        require(len(data) == size, "tensor dimension")
        a = fmpz_mat(rows, size//rows, data)
        out.append((M*a).transpose().entries())
    return deg[1:] + deg[:1], out


def root(polys):
    # Substitute the signed coordinate before converting any axis.
    ps = [p.compose(t, 2*k-1, z) for p in polys]
    deg = tuple(int(max(ns)) for ns in zip(*(p.degrees() for p in ps), strict=True))
    require(len(deg) == 3 and min(deg) >= 0, "degree tuple")
    scale = lcm(*(int(q.denominator) for p in ps for q in p.coeffs()))
    require(scale > 0, "denominator")
    arrays = []
    for p in ps:
        values = (scale*p).to_dict()
        require(all(v.denominator == 1 for v in values.values()), "noninteger")
        indices = product(*(range(n+1) for n in deg))
        data = [int(values.get(idx, 0)) for idx in indices]
        require(sum(v != 0 for v in data) == len(values), "omitted monomial")
        arrays.append(data)
    shape = deg
    for _ in range(3):
        shape, arrays = turn(shape, arrays, "power")
    require(shape == deg, "axis rotation")
    return deg, arrays


def certified(arrays):
    if len(arrays) == 1:
        return min(arrays[0]) > 0
    require(len(arrays) == 3, "test arity")
    for a, b, c in zip(*arrays, strict=True):
        if c < 0 or 400**2*(a*a + max(0, b)**2) > 639**2*c*c:
            return False
    return True


def cover(deg, arrays, path=""):
    if certified(arrays):
        return ".", len(path)
    require(len(path) < 18, ("uncovered box", path))
    left, dl = cover(*turn(deg, arrays, "left"), path+"0")
    right, dr = cover(*turn(deg, arrays, "right"), path+"1")
    return "+"+left+right, max(dl, dr)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--emit", action="store_true")
    args = parser.parse_args()
    source = (HERE / "coefficients.txt").read_bytes()
    groups = tests([int(s) for s in source.split()])
    require([name for name, ps in groups] ==
            ["angle", "label", "complement", "fixed", "moving"], "group order")
    require([len(ps) for name, ps in groups] == [1, 1, 1, 3, 3], "group sizes")
    payload = ""
    total = 0
    for name, ps in groups:
        deg, arrays = root(ps)
        tree, depth = cover(deg, arrays)
        count = tree.count(".")
        require(count == tree.count("+")+1, "binary tree")
        print(name, deg, "leaves", count, "max depth", depth, file=sys.stderr, flush=True)
        payload += name + " " + tree + "\n"
        total += count
    if args.emit:
        sys.stdout.buffer.write(payload.encode("ascii"))
    else:
        require(payload.encode("ascii") == (HERE / "cover.txt").read_bytes(),
                "cover file mismatch")
    print("PASS at 639/400 with", total, "leaves", file=sys.stderr)


if __name__ == "__main__":
    main()
