"""Integer-coordinate witness search. Input is a positive rational r < C_*.
Usage: python3 -B witness.py 1
The search has no practical size bound. Indices in the output start at zero.
"""
from fractions import Fraction
from heapq import heappop, heappush
from itertools import combinations, count, product
from math import isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent


def sub(p, q):
    return p[0]-q[0], p[1]-q[1]


def dot(p, q):
    return p[0]*q[0]+p[1]*q[1]


def norm2(p):
    return dot(p, p)


def triangulate(points):
    """Return None on a forbidden triple or quadruple. Otherwise list all faces."""
    faces = []
    for i, j, k in combinations(range(len(points)), 3):
        p = points[i]
        u, v = sub(points[j], p), sub(points[k], p)
        det = u[0]*v[1]-u[1]*v[0]
        if det == 0:
            return None
        a, b = norm2(u), norm2(v)
        c = a*v[1]-b*u[1], b*u[0]-a*v[0]
        empty = True
        for l, other in enumerate(points):
            if l in (i, j, k):
                continue
            w = sub(other, p)
            test = det*(det*norm2(w)-dot(c, w))
            if test == 0:
                return None
            if test < 0:
                empty = False  # Continue checking for cocircularities.
        if empty:
            faces.append((i, j, k))
    return faces


def search_pairs(points, faces, stage, r):
    mul = 1 << (2*stage)
    adj = [dict() for p in points]
    for face in faces:
        for i, j in combinations(face, 2):
            w = isqrt(mul*norm2(sub(points[i], points[j])))
            adj[i][j] = adj[j][i] = w
    for source in range(len(points)-1):
        d = {source: 0}
        todo = [(0, source)]
        while todo:
            cost, i = heappop(todo)
            if cost != d[i]:
                continue
            for k, w in adj[i].items():
                if k not in d or cost+w < d[k]:
                    d[k] = cost+w
                    heappush(todo, (cost+w, k))
        if len(d) != len(points):
            raise ArithmeticError("disconnected triangulation")
        for j in range(source+1, len(points)):
            sep2 = norm2(sub(points[source], points[j]))
            if (d[j]*r.denominator)**2 > mul*r.numerator**2*sep2:
                return {'points': points, 'faces': faces, 'pair': (source, j),
                        'stage': stage, 'integer_distance': d[j], 'r': str(r)}


def search(r):
    if not isinstance(r, Fraction) or r <= 0:
        raise ValueError("expected a positive rational")
    for stage in count(1):
        box = list(product(range(-stage, stage+1), repeat=2))
        # Every vertical line contains at most two points in general position.
        for n in range(3, 2*(2*stage+1)+1):
            for points in combinations(box, n):
                faces = triangulate(points)
                if faces is not None:
                    result = search_pairs(points, faces, stage, r)
                    if result is not None:
                        return result


if __name__ == '__main__':
    if hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    if len(sys.argv) != 2:
        raise SystemExit("supply one rational threshold below the proved level")
    print(json.dumps(search(Fraction(sys.argv[1]))))
