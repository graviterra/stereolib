#!/usr/bin/env python3
"""Exact closed-interval queries for the eight-site cube graph.

  python3 -B tools/ring_cube_interval.py 1000 --interval 999/1000 999001/1000000
  python3 -B tools/ring_cube_interval.py 1000 --interval 9989/10000 999/1000
  python3 -B tools/ring_cube_interval.py 1000 --words 100

The default scene follows UniversalGuardScene.lean with t=1/n and V
denoting V'. The shared ordinary length is VA. The default interval is
[1−6/(5n),1−4/(5n)]. The 22-row cutoff n≥3 uses the exact interval
certificate in validation/check_ring_cube_bounds.py. The stricter all-angle
and distance screen there holds across the interval for n≥73.

crosses means that the interval contains the unique planar length.
strict_robust means that every length admits a drawing with the strict
XBY guard. pucker_signs reports signs of det(B-X,C-X,Y-X) when that
guard is replaced by XY≥1. Use --pucker to emit this second scene.

--words M uses one shared VA length on [1−1/n,1−4/(5n)] and requires
2 ≤ M ≤ n/10. Word i changes only the UAV cosine to −1/(n+i).
At its unique failure length all other words pass. Every rational length
in the span passes every word. The output gives the minimum universal
test set by index and expands the probes when the listing is small.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F

if __package__:
    from .ring_fan_gap import length_input
else:
    from ring_fan_gap import length_input


def domain(n: int) -> tuple[F, F]:
    """Closed domain of the explicit geometric estimate."""
    if type(n) is not int or n < 3:
        raise ValueError("expected an integer n ≥ 3")
    return 1 - F(6, 5 * n), 1 - F(4, 5 * n)


def _exact(value: F | int) -> dict[str, str]:
    return {"lower": str(value), "upper": str(value)}


def scene(n: int, *, pucker: bool = False) -> dict:
    """Emit the 22 rows in Lean order, optionally substituting clearance."""
    domain(n)
    rows = []
    for i, j in (("X", "U"), ("Y", "V")):
        rows.extend(["bond", k, i, _exact(1)] for k in ("B", "C", j))
        rows.extend(
            ["bend", a, i, b, _exact(0)] for a, b in (("B", "C"), ("B", j), ("C", j))
        )
    rows.extend(
        [
            ["bond", "U", "A", _exact(1)],
            ["bond", "V", "A", {"lower": "0", "openLeft": True}],
            ["bend", "U", "A", "V", _exact(F(-1, n))],
            ["nonbond", "X", "Y", {"lower": "1"}]
            if pucker
            else [
                "bend",
                "X",
                "B",
                "Y",
                {"lower": "0", "upper": "1/50", "openLeft": True, "openRight": True},
            ],
        ]
    )
    rows.extend(["bond", i, j, _exact(1)] for i, j in ("BA", "CD", "UD", "VD"))
    rows.extend(
        [
            ["hand", "X", "B", "C", "U", "negative"],
            ["hand", "Y", "B", "C", "V", "positive"],
        ]
    )
    return {
        "sites": list("BCXYUVAD"),
        "constraints": rows,
        "readouts": [],
        "parameters": [["V", "A"]],
    }


def _threshold(n: int) -> str:
    # Preserve the radical when its expanded radicand exceeds Python's
    # decimal serialization limit even though both endpoints fit.
    limit = sys.get_int_max_str_digits()
    radicand = f"{n}^2+1" if limit and 2 * len(str(n)) > limit else str(n * n + 1)
    return f"(sqrt({radicand})-1)/{n}"


def query(n: int, lo: F, hi: F) -> dict:
    """Use monotonicity of n*r² + 2*r − n on the entire allowed interval."""
    lower, upper = domain(n)
    if any(type(r) not in (int, F) for r in (lo, hi)) or not lower <= lo <= hi <= upper:
        raise ValueError(
            f"expected rational endpoints satisfying {lower} ≤ lo ≤ hi ≤ {upper}"
        )

    def sign(r: F) -> int:
        value = n * r * r + 2 * r - n
        return (value > 0) - (value < 0)

    a, b = sign(lo), sign(hi)
    crosses = a <= 0 <= b
    return {
        "n": n,
        "interval": [str(lo), str(hi)],
        "threshold": _threshold(n),
        "crosses": crosses,
        "strict_robust": not crosses,
        "pucker_condition": "replace XBY by XY >= 1",
        "pucker_signs": list(range(a, b + 1)),
    }


def cluster(n: int, words: int) -> dict:
    """Return word zero and a rule for all words, with bounded expansion."""
    _, hi = domain(n)
    if type(words) is not int or words < 2 or 10 * words > n:
        raise ValueError("expected at least two words with 10*words ≤ n")
    out = scene(n)
    block = {
        "n": n,
        "words": words,
        "span": [str(1 - F(1, n)), str(hi)],
        "minimum_universal_probes": words,
        "rational_failures": [],
        "index_rule": {
            "indices": "0 <= i < words",
            "constraint_index": 14,
            "cosine_UAV": "-1/(n+i)",
            "probe": "(sqrt((n+i)^2+1)-1)/(n+i)",
            "fails_only": "i",
        },
    }
    # Bound both the number of entries and the digits in their coefficients.
    if words <= 1000 and words * (1 + len(str(n))) <= 20000:
        block["probes"] = [
            {"word": i, "cosine_UAV": str(F(-1, n + i)), "length": _threshold(n + i)}
            for i in range(words)
        ]
    out["cluster"] = block
    return out


def main() -> None:
    cli = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    cli.add_argument("n", type=int)
    cli.add_argument("--interval", nargs=2, metavar=("LO", "HI"))
    cli.add_argument("--pucker", action="store_true", help="emit the clearance scene")
    cli.add_argument(
        "--words",
        type=int,
        metavar="M",
        help="emit M strict words and their required shared-length probes",
    )
    args = cli.parse_args()
    try:
        if args.words is not None:
            if args.interval is not None or args.pucker:
                cli.error(
                    "--words has its own strict scene and span. Omit --interval and --pucker."
                )
            print(json.dumps(cluster(args.n, args.words)))
            return
        lo, hi = (
            domain(args.n)
            if args.interval is None
            else map(length_input, args.interval)
        )
        out = scene(args.n, pucker=args.pucker)
        out["query"] = query(args.n, lo, hi)
        print(json.dumps(out))
    except (ValueError, ZeroDivisionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
