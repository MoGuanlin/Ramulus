#!/usr/bin/env python3
"""Exact algebraic identities of Section 6 of proof_chains.pdf."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path

import sympy as S

HERE = Path(__file__).resolve().parent


def produce():
    q, a, astar = S.symbols("q a a_star", real=True)
    h = S.symbols("h", positive=True)
    U, Mx, My = S.symbols("U M_x M_y", real=True)
    identities = []

    def zero(name, expression):
        reduced = S.simplify(S.trigsimp(S.expand_trig(expression)))
        if reduced != 0:
            raise ArithmeticError(f"identity failed: {name}: {reduced}")
        identities.append(name)

    def d(x):
        return S.sqrt(1 - x*x)

    def A(x):
        return S.asin(x)/x

    def B(x):
        return (S.cos(x) - d(x))/(x*S.cos(q))

    def J(x):
        return (S.cos(q+x) - d(x)*S.cos(q))/x

    def T(x):
        return (S.sin(q+x) - d(x)*S.sin(q))/x

    zero("midpoint/contact conversion J+T*tan(q)=B", J(a)+T(a)*S.tan(q)-B(a))
    for e in (1, -1):
        label = "+" if e == 1 else "-"
        Ox = Mx-h*d(a)*S.cos(q)/a
        Oy = My-e*h*d(a)*S.sin(q)/a
        vx = Ox+h*S.cos(q+a)/a
        vy = Oy+e*h*S.sin(q+a)/a
        y0 = My+e*h*T(a)
        cx = Mx-(y0-My)*S.tan(e*q)
        zero(f"sign {label}: true terminal height", vy-y0)
        zero(f"sign {label}: contact lies on gate line",
             (cx-Mx)*S.cos(q)+(y0-My)*e*S.sin(q))
        zero(f"sign {label}: midpoint to terminal", vx-Mx-h*J(a))
        zero(f"sign {label}: contact to terminal", vx-cx-h*B(a))
        upper = h*A(a)-e*h
        lower = h*A(a)+e*h
        zero(f"sign {label}: actual terminal mean", (upper+lower)/2-h*A(a))
        zero(f"sign {label}: terminal rail difference", upper-lower+2*e*h)

    A1 = S.sin(a)-a*S.cos(a)
    B1 = 1/d(a)-S.cos(a)-a*S.sin(a)
    zero("terminal inverse derivative", S.diff(T(a), a)-(-S.cos(q)*A1+S.sin(q)*B1)/a**2)
    zero("positive B1 derivative formula", S.diff(B1,a)-a*((1-a*a)**(-S.Rational(3,2))-S.cos(a)))
    W = S.cos(q+a)-d(a)*S.cos(q)
    zero("midpoint cost derivative", S.diff(J(a),a)-((-S.sin(q+a)+a*S.cos(q)/d(a))/a-W/a**2))
    fq = S.symbols("f_q", real=True)
    zero("residual with J equals residual with B plus height term",
         (A(a)-fq-U*J(a))-(A(a)-fq-U*B(a)+U*T(a)*S.tan(q)))

    D, dr, H, X, f0, dH, dX = S.symbols("D d H X f_0 Delta_H Delta_X", real=True)
    P = 2*D+2*(H+dH+h*A(a))
    L = 2*(D*dr+X+dX+h*J(a))
    actual = (P-U*L).subs(H, U*X+D*f0-h*fq).subs(f0, U*dr-1)
    expected = 2*h*(A(astar)-fq-U*J(astar)) + 2*(dH-U*dX+h*((A(a)-U*J(a))-(A(astar)-U*J(astar))))
    zero("two mirrored wings and matching root residual", actual-expected)

    e, zstar, dY, Y = S.symbols("e z_star Delta_Y Y", real=True, nonzero=True)
    zn = ((Y+e*h*zstar)-(Y+dY))/(e*h)
    zero("frozen normalized height error for either sign", zn-zstar+dY/(e*h))

    return {
        "status": "PASS_EXACT_IDENTITIES",
        "sympy_version": S.__version__,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "identities": identities,
        "identity_count": len(identities),
        "scope": "Exact algebraic identities of Section 6 of proof_chains.pdf."
    }


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    result = produce()
    path = HERE / "results" / "symbolic_checks.json"
    if args.replay:
        if json.loads(path.read_text()) != result:
            raise ArithmeticError("symbolic replay discrepancy")
        print("PASS exact symbolic replay", path)
    else:
        path.parent.mkdir(exist_ok=True)
        with path.open("x") as handle:
            json.dump(result, handle, indent=2)
            handle.write("\n")
        print("PASS wrote", path)
    print("exact identities:", result["identity_count"])


if __name__ == "__main__":
    main()
