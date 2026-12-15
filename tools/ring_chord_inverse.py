"""Invert three positive opposite squared distances of a six-ring.

The integer calculation encloses both algebraic roots and the inferred
unit bond square s and two-step ratio q. Decimal coordinates independently
check all fifteen pair distances. Only the rational brackets are certified.
Equal readings allow every central ring with 1 < q <= 3 and s = A/(q+1).
The displayed fit then selects q = 3.

Pass --chair-report a JSON file from ring_chair_audit.py --rdkit, or -
for a pipe. Only its three carbon chords enter the free inverse. A separate
calibrated estimate also uses the mean squared bond length.
No force-field, conformational stability or experimental claim follows.
"""

from __future__ import annotations

import argparse
import json
import math
import sys
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from typing import Any, NamedTuple

Triple = tuple[F, F, F]
Interval = tuple[F, F]
Point = tuple[D, D, D]
Report = dict[str, Any]


class Fit(NamedTuple):
    d: Interval
    t: Interval
    s: Interval
    q: Interval
    precision: int


def enclose(abc: Triple) -> Fit:
    """Clear denominators, then isolate T and sqrt(discriminant) on one grid."""
    if len(abc) != 3 or min(abc) <= 0:
        raise ValueError("supply three strictly positive squared distances")
    denominator = math.lcm(*(x.denominator for x in abc))
    weights = [int(x * denominator) for x in abc]
    # Resolution is relative to the smallest positive integer unit.
    # Extra precision also protects the coordinate replay when aspect
    # ratios are extreme or the three readings nearly coincide.
    bits = 256 + 2 * max(weights).bit_length()
    scale = denominator << bits
    a, b, c = (x << bits for x in weights)
    total, product = a + b + c, a * b * c
    delta = ((a - b) ** 2 + (b - c) ** 2 + (c - a) ** 2) // 2
    root = math.isqrt(delta)
    dl = F(total + root, 3 * scale)
    du = F(total + root + int(root**2 != delta), 3 * scale)

    # The increasing cubic is negative at zero. AM-GM gives T <= total/6.
    low, high = 0, total // 6 + 1
    while high - low > 1:
        middle = (low + high) // 2
        if middle**2 * (total + 2 * middle) <= product:
            low = middle
        else:
            high = middle
    if low**2 * (total + 2 * low) == product:
        high = low
    tl, tu = F(low, scale), min(F(high, scale), F(total, 6 * scale))
    if not 0 < tl <= tu < dl:
        raise ArithmeticError("failed to isolate positive roots")
    s = ((dl - tu) / 2, (du - tl) / 2)
    q = ((du + tl) / (du - tl), (dl + tu) / (dl - tu))
    if not 1 < q[0] <= q[1] <= 3 or (delta and q[1] >= 3):
        raise ArithmeticError("failed to isolate the angle")
    return Fit((dl, du), (tl, tu), s, q, bits // 3 + 32)


def decimal(x: F) -> D:
    return D(x.numerator) / x.denominator


def midpoint(bounds: Interval) -> D:
    return decimal((bounds[0] + bounds[1]) / 2)


def coordinates(abc: Triple, fit: Fit) -> list[Point]:
    """Factor the planar Gram matrix and place the doubled midpoints on z."""
    with localcontext() as ctx:
        ctx.prec = fit.precision
        order = sorted(range(3), key=lambda i: abc[i], reverse=True)
        a, b, c = (decimal(abc[i]) for i in order)
        t = midpoint(fit.t)
        x = a.sqrt()
        y = -t / x
        v = (b - y**2).sqrt()
        w = (-t - y**2) / v
        # Rationalize 2D-A-B to avoid cancellation near the boat.
        delta = ((a - b) ** 2 + (b - c) ** 2 + (c - a) ** 2) / 2
        h = D(0) if a == b else (a - b) ** 2 / (2 * delta.sqrt() + (a - c) + (b - c))
        vectors = [(x, D(0), D(0)), (y, v, h.sqrt()), (y, w, -(h + (b - c)).sqrt())]
        points = []
        for i in range(6):
            u0, u1, z = vectors[order.index(i % 3)]
            sign = (-1) ** i
            points.append((sign * u0 / 2, sign * u1 / 2, z / 2))
        return points


def residual(abc: Triple, fit: Fit) -> D:
    """Maximum relative error in the six edges, six spans and three chords."""
    with localcontext() as ctx:
        ctx.prec = fit.precision
        p = coordinates(abc, fit)
        s, q = midpoint(fit.s), midpoint(fit.q)
        errors = []
        for i in range(6):
            for j in range(i + 1, 6):
                step = min(j - i, 6 - (j - i))
                target = (s, s * q, decimal(abc[i % 3]))[step - 1]
                measured = sum((x - y) ** 2 for x, y in zip(p[i], p[j]))
                errors.append(abs(measured / target - 1))
        result = max(errors)
        if result > D("1e-60"):
            raise ArithmeticError(f"spatial replay failed with residual {result}")
        return result


def audit(abc: Triple, *, points: bool = False) -> Report:
    fit = enclose(abc)
    cases = sorted(set(permutations(abc)))
    worst = D(0)
    for values in cases:
        if enclose(values) != fit:
            raise ArithmeticError("permutation changed a bracket")
        worst = max(worst, residual(values, fit))
    # Preserve the distance to the endpoints 1 and 3 for tiny asymmetries.
    with localcontext() as ctx:
        ctx.prec = fit.precision
        q, s = str(midpoint(fit.q)), str(midpoint(fit.s))
    return {
        "opposite_squares": list(map(str, abc)),
        "permutations": len(cases),
        "maximum_relative_residual": str(worst),
        "q_unique": min(abc) != max(abc),
        "q_decimal": q,
        "bond_square_decimal": s,
        **(
            {"xyz": [list(map(str, p)) for p in coordinates(abc, fit)]}
            if points
            else {}
        ),
        "exact_brackets": {
            k: list(map(str, getattr(fit, k))) for k in ("d", "t", "s", "q")
        },
    }


def control(record: Report) -> Report:
    """Read the decimal carbon coordinates as rationals, without fitting H."""
    points = [[F(str(x)) for x in p] for p in record["carbon_xyz_angstrom"]]
    if len(points) != 6 or any(len(p) != 3 for p in points):
        raise ValueError("expected six carbon positions in three dimensions")

    def distance(i: int, j: int) -> F:
        return sum(((x - y) ** 2 for x, y in zip(points[i % 6], points[j % 6])), F(0))

    abc = (distance(0, 3), distance(1, 4), distance(2, 5))
    fit = enclose(abc)
    s, q = float(midpoint(fit.s)), float(midpoint(fit.q))
    edges = [float(distance(i, i + 1)) for i in range(6)]
    spans = [float(distance(i, i + 2)) for i in range(6)]
    angles = []
    for i, span in enumerate(spans):
        u, v = edges[i], edges[(i + 1) % 6]
        angles.append(math.degrees(math.acos((u + v - span) / (2 * math.sqrt(u * v)))))
    angle = math.degrees(math.acos(1 - q / 2))
    mean_square = sum(edges) / 6
    q_cal = float(midpoint(fit.d)) / mean_square - 1
    angle_cal = math.degrees(math.acos(1 - q_cal / 2)) if 1 < q_cal <= 3 else None
    return {
        "optimizer_status": record["status"],
        "raw_chord_squares": list(map(float, abc)),
        "q_fit": q,
        "ideal_reconstruction_relative_residual": str(residual(abc, fit)),
        "fit_angle_deg": angle,
        "observed_angle_range_deg": [min(angles), max(angles)],
        "max_angle_error_deg": max(abs(x - angle) for x in angles),
        "fit_bond_angstrom": math.sqrt(s),
        "observed_rms_bond_angstrom": math.sqrt(mean_square),
        "using_rms_bond": {
            "q": q_cal,
            "estimated_angle_deg": angle_cal,
            "max_angle_error_deg": (
                max(abs(x - angle_cal) for x in angles)
                if angle_cal is not None
                else None
            ),
        },
        "max_bond_error_angstrom": max(abs(math.sqrt(x) - math.sqrt(s)) for x in edges),
        "max_span_error_angstrom": max(
            abs(math.sqrt(x) - math.sqrt(s * q)) for x in spans
        ),
    }


def controls(data: Report) -> Report:
    panel = data["cyclohexane"]
    fields = panel["fields"]
    if not isinstance(fields, dict) or not all(
        isinstance(seeds, dict) for seeds in fields.values()
    ):
        raise ValueError("expected a mapping of force fields to seed records")
    return {
        "rdkit": panel["rdkit"],
        "scope": "The free fit uses only the three opposite squared lengths. Its residual checks the ideal fit internally. The other twelve distances are held out of this fit. The separate calibrated angle estimate uses all six bond lengths too.",
        "fields": {
            name: {seed: control(record) for seed, record in seeds.items()}
            for name, seeds in fields.items()
        },
    }


def examples() -> list[Triple]:
    tiny = F(1, 10**90)
    return [
        (F(1), F(1), F(1)),
        (F(11, 3), F(11, 3), F(25, 9)),
        (F(27, 7), F(15, 7), F(15, 7)),
        (F(1, 7), F(2, 5), F(13, 3)),
        (1 - tiny, F(1), 1 + tiny),
        (tiny, F(1), 1 / tiny),
        (tiny, 2 * tiny, 3 * tiny),
        (1 / tiny, 2 / tiny, 3 / tiny),
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--abc", nargs=3, action="append", metavar=("A", "B", "C"))
    parser.add_argument(
        "--points", action="store_true", help="include reconstructed ideal coordinates"
    )
    parser.add_argument("--chair-report", help="ring_chair_audit.py --rdkit JSON or -")
    args = parser.parse_args()
    try:
        result: Report = {}
        if args.abc or not args.chair_report:
            samples = (
                [(F(a), F(b), F(c)) for a, b, c in args.abc] if args.abc else examples()
            )
            result["inverse"] = [
                audit(sample, points=args.points) for sample in samples
            ]
        if args.chair_report:
            data = (
                json.load(sys.stdin, parse_float=F)
                if args.chair_report == "-"
                else json.loads(
                    Path(args.chair_report).read_text(encoding="utf-8"), parse_float=F
                )
            )
            result["held_out"] = controls(data)
        output = json.dumps(result, allow_nan=False, indent=2)
    except (ValueError, ArithmeticError, OSError, KeyError, TypeError) as error:
        parser.error(str(error))
    print(output)


if __name__ == "__main__":
    main()
