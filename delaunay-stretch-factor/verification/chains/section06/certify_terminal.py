#!/usr/bin/env python3
"""Interval certificate for Lemma 6.5 of proof_chains.pdf.

The program reads the endpoint balls of ../section05/results/geometry_256.json.
Run python3 -B certify_terminal.py --replay to compare with results/ without
writing.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path

import flint
from flint import arb, ctx

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parent
INPUT_NAME = "section05/results/geometry_256.json"
INPUT_SHA256 = "5f98fb2c20fd6d64c861898863940713a79143736a5ceada4bf6906b3a89c4f3"


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def rat(value):
    value = Q(value)
    return arb(value.numerator) / value.denominator


def interval(lo, hi):
    require(Q(lo) <= Q(hi), "reversed rational interval")
    return rat(lo).union(rat(hi))


def dyadic(pair):
    require(len(pair) == 2, "bad dyadic encoding")
    mantissa, exponent = map(int, pair)
    return Q(mantissa) * Q(2) ** exponent


def exact_arb_value(value):
    require(value.is_exact(), "endpoint is not exact")
    return dyadic(value.mid().man_exp())


def source_bounds(item):
    midpoint, radius = dyadic(item["mid"]), dyadic(item["rad"])
    require(radius >= 0, "negative source radius")
    return midpoint - radius, midpoint + radius


def decode(item):
    lo, hi = source_bounds(item)
    value = interval(lo, hi)
    require(value.is_finite(), "nonfinite decoded ball")
    require(exact_arb_value(value.lower()) <= lo, "lost lower source endpoint")
    require(exact_arb_value(value.upper()) >= hi, "lost upper source endpoint")
    return value


def read_all_balls(obj):
    if isinstance(obj, dict):
        count = 0
        if "mid" in obj or "rad" in obj:
            require("mid" in obj and "rad" in obj, "incomplete ball")
            decode(obj)
            count = 1
        return count + sum(read_all_balls(v) for v in obj.values())
    if isinstance(obj, list):
        return sum(read_all_balls(v) for v in obj)
    return 0


def encode(obj):
    if isinstance(obj, arb):
        require(obj.is_finite(), "nonfinite output ball")
        m, e = obj.mid().man_exp()
        r, f = obj.rad().man_exp()
        return {"mid": [str(m), int(e)], "rad": [str(r), int(f)],
                "display": str(obj)}
    if isinstance(obj, Q):
        return str(obj)
    if isinstance(obj, dict):
        return {k: encode(v) for k, v in obj.items()}
    if isinstance(obj, (tuple, list)):
        return [encode(v) for v in obj]
    return obj


def T(q, a):
    return ((q + a).sin() - (1 - a * a).sqrt() * q.sin()) / a


def terminal_values(q, a, U, f_q):
    d = (1 - a * a).sqrt()
    A = a.asin() / a
    B = (a.cos() - d) / (a * q.cos())
    J = ((q + a).cos() - d * q.cos()) / a
    return {"mean_A": A, "contact_span_B": B, "midpoint_span_J": J,
            "Psi": A - f_q - U * J}


def produce():
    ctx.prec = 256
    raw = (PROJECT / INPUT_NAME).read_bytes()
    source_hash = hashlib.sha256(raw).hexdigest()
    require(source_hash == INPUT_SHA256, "hash of the input file")
    source = json.loads(raw)
    require(source["status"] == "PASS_GEOMETRY", "wrong source type")
    ball_count = read_all_balls(source)
    require(ball_count == 9254, "number of balls in the input file")

    ep = source["endpoint_values"]
    q, sq, zq = (decode(ep[k]) for k in ("q", "sigma_q", "zq"))
    Uminus, Uplus = Q(159349860184618, 10**14), Q(159349860184619, 10**14)
    U = interval(Uminus, Uplus)
    require(q > rat(-Q(2, 5)) and q < rat(-Q(199, 500)), "phase outside terminal box")
    require(sq > 0 and sq < 1, "invalid characteristic control")

    d = (1 - sq * sq).sqrt()
    F = (1 - U * sq * q.cos()) / d + U * d * q.sin()
    F_sigma = (sq - U * q.cos() - U * sq * (1 - sq * sq) * q.sin()) / d**3
    f_q = F - sq * F_sigma

    # Exact bound for all n for the coordinates and means of the frozen circles:
    # 2400(n+1) delta_n = beta h_n.
    beta = Q(2400, 10**12)
    z_all = zq + interval(-beta, beta)
    require(z_all > rat(Q(407, 500)) and z_all < rat(Q(817, 1000)),
            "frozen height outside the terminal box")

    alo, ahi = Q(712665, 10**6), Q(712667, 10**6)
    require(Q(7, 10) < alo < ahi < Q(29, 40), "bad terminal subinterval")
    left_margin = T(q, rat(alo)) - z_all
    right_margin = z_all - T(q, rat(ahi))
    require(left_margin > 0, "terminal lower bracket failed")
    require(right_margin > 0, "terminal upper bracket failed")

    # On the full coarse terminal box, the other derivative term is
    # negative, so this positive lower bound is valid for -T'_q(a).
    a0, a1 = rat(Q(7, 10)), rat(Q(29, 40))
    slope_floor = rat(Q(2, 5)).cos() * (a0.sin() - a0 * a0.cos()) / a1**2
    require(slope_floor > rat(Q(19, 100)), "terminal inverse derivative guard failed")

    values = terminal_values(q, interval(alo, ahi), U, f_q)
    psi = values["Psi"]
    lower_bound, upper_bound = -Q(3, 1000), -Q(1, 400)
    require(psi > rat(lower_bound), "residual lower bound failed")
    require(psi < rat(upper_bound), "residual upper bound failed")

    # Derivative bounds on the whole terminal box, and the resulting error for all n.
    A_derivative_bound = (Q(29, 40) * Q(3, 2) + 2) / Q(7, 10)**2
    J_derivative_bound = (1 + Q(29, 40) * Q(3, 2)) / Q(7, 10) + 2 / Q(7, 10)**2
    require(A_derivative_bound < 7, "A derivative bound failed")
    require(J_derivative_bound < 8, "J derivative bound failed")
    require(7 + Q(8, 5) * 8 < 20, "K derivative bound failed")
    control_error = beta * Q(100, 19)
    precap_error = 2 * beta * Q(13, 5)
    total_error = precap_error + 2 * 20 * control_error
    require(total_error < Q(1, 10**6), "all-n residual error guard failed")
    residual_lower = 2 * lower_bound - Q(1, 10**6)
    residual_upper = 2 * upper_bound + Q(1, 10**6)
    require(residual_lower < residual_upper < 0, "signed all-n consequence failed")

    mid, rad = dyadic(ep["sigma_q"]["mid"]), dyadic(ep["sigma_q"]["rad"])
    bad = rat(mid).union(rat(mid + rad))
    require(exact_arb_value(bad.lower()) > mid - rad,
            "one-sided decoding passed the endpoint test")

    return encode({
        "status": "PASS_TERMINAL_RESIDUAL",
        "proposition": "For every integer n>=0 and the chains Q_n of Theorem 5.1: "
                       "-(6001/1000000)h_n < P_n-U L_n < -(4999/1000000)h_n < 0.",
        "bits": 256, "python_flint_version": flint.__version__,
        "source": INPUT_NAME, "source_sha256": source_hash,
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "all_source_balls_read_with_two_sided_decoding": ball_count,
        "boxes": {"q": q, "sigma_q": sq, "U": U, "reference_zq": zq,
                  "reference_and_all_frozen_z": z_all,
                  "reference_and_all_frozen_a": interval(alo, ahi)},
        "f_q": f_q,
        "terminal_bracket": {"exact_a_lower": alo, "exact_a_upper": ahi,
                             "T_lower_minus_all_z": left_margin,
                             "all_z_minus_T_upper": right_margin,
                             "global_inverse_slope_floor": slope_floor},
        "terminal_values": values,
        "residual_tests": {"exact_Psi_lower": lower_bound, "exact_Psi_upper": upper_bound,
                           "lower_margin": psi - rat(lower_bound),
                           "upper_margin": rat(upper_bound) - psi},
        "uniform_rational_constants": {
            "beta": beta, "A_derivative_bound": A_derivative_bound,
            "J_derivative_bound": J_derivative_bound,
            "K_derivative_bound_strict": Q(20), "control_error_over_beta": Q(100, 19),
            "control_error": control_error, "two_wing_precap_error_over_h": precap_error,
            "two_wing_total_error_over_h": total_error,
            "relaxed_error_over_h": Q(1, 10**6),
            "actual_residual_lower_over_h": residual_lower,
            "actual_residual_upper_over_h": residual_upper},
        "asymmetric_decoder_rejected_by_exact_endpoint_test": True,
        "scope": "Enclosure of the terminal expression. The bounds for all n use it together with Lemmas 6.3 and 6.4 of proof_chains.pdf."
    })


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true")
    args = parser.parse_args()
    report = produce()
    destination = HERE / "results" / "terminal_256.json"
    if args.replay:
        require(json.loads(destination.read_text()) == report, "exact replay discrepancy")
        print("PASS exact replay", destination)
    else:
        destination.parent.mkdir(exist_ok=True)
        with destination.open("x") as handle:
            json.dump(report, handle, indent=2)
            handle.write("\n")
        print("PASS wrote", destination)
    print(json.dumps({"Psi": report["terminal_values"]["Psi"],
                      "terminal_bracket": report["terminal_bracket"],
                      "uniform_rational_constants": report["uniform_rational_constants"]}, indent=2))


if __name__ == "__main__":
    main()
