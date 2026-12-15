#!/usr/bin/env python3
"""Five sites, two opposite hands and an isolated forbidden length.

  python3 -B tools/ring_fan_gap.py
  python3 -B tools/ring_fan_gap.py --cage --squared 2
  python3 -B tools/ring_fan_gap.py --cage --both --squared 3/2 3/2

The default fixes AX=1 and takes AY as an ordinary length parameter.
With --both the parameter order is AX, AY. Each pair in parameters is
linked to the shared ordinary length by Design.lengthF. Optional query
values are their rational squares. The strict cosine test fails at
antipodal X and Y. This is an exact labeled geometric model.

--cage uses the six-bond K₂,₃ graph. Three incident bend cosines of 1/2
at X force the unit base distances when AX=1. With --cage --both those
distances are explicit nonbond measurements instead.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F


def scene(*, both: bool = False, cage: bool = False) -> dict:
    """Return the same geometric rows for every assignment of lengths."""
    parameters = [["A", "X"], ["A", "Y"]] if both else [["A", "Y"]]
    rows = []
    for i, j in ("BC", "BA", "CA"):
        if cage and not both:
            rows.append(["bend", i, "X", j, {"lower": "1/2", "upper": "1/2"}])
        else:
            rows.append(
                ["nonbond" if cage else "bond", i, j, {"lower": "1", "upper": "1"}]
            )
    for i, j in ("BX", "CX", "BY", "CY", "AX", "AY"):
        band = (
            {"lower": "0", "openLeft": True}
            if [i, j] in parameters
            else {"lower": "1", "upper": "1"}
        )
        rows.append(["bond", i, j, band])
    rows.extend(
        [
            ["hand", "X", "C", "B", "A", "positive"],
            ["hand", "Y", "C", "B", "A", "negative"],
            ["bend", "X", "B", "Y", {"lower": "-1/2", "openLeft": True}],
        ]
    )
    return {
        "sites": list("BCAXY"),
        "constraints": rows,
        "readouts": [],
        "parameters": parameters,
    }


def feasible(ay2: F, ax2: F = F(1)) -> bool:
    """Exact criterion in squared lengths. The parameter bonds use lengths."""
    return 0 < ax2 < 3 and 0 < ay2 < 3 and ax2 + ay2 != 3


def length_input(value: str) -> F:
    """Check a compact exponent before Fraction expands it into an integer."""
    exponent = value.lower().partition("e")[2]
    if exponent and abs(int(exponent)) > (sys.get_int_max_str_digits() or 4300):
        raise ValueError("decimal exponent is too large, use an explicit ratio")
    return F(value)


def main() -> None:
    cli = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    cli.add_argument("--both", action="store_true", help="vary both AX and AY")
    cli.add_argument(
        "--cage", action="store_true", help="use only the six bonds at X and Y"
    )
    cli.add_argument(
        "--squared", nargs="+", help="query rational squares in parameter order"
    )
    args = cli.parse_args()
    out = scene(both=args.both, cage=args.cage)
    if args.squared:
        if len(args.squared) != len(out["parameters"]):
            cli.error("supply one square per parameter")
        try:
            squares = list(map(length_input, args.squared))
            out["query"] = {
                "squared": list(map(str, squares)),
                "feasible": feasible(*reversed(squares)),
            }
        except (ValueError, ZeroDivisionError) as exc:
            cli.error(str(exc))
    print(json.dumps(out))


if __name__ == "__main__":
    main()
