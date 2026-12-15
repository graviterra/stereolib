#!/usr/bin/env python3
"""A seven-site bridge whose feasible ordinary lengths omit one interior value.

  python3 -B tools/ring_square_bridge.py --screen --length 19/20
  python3 -B tools/ring_square_bridge.py --screen --length gap

VA is shared as an ordinary length by Design.lengthF. The optional
screen bounds all remaining bend cosines, requires nonbonded distances
above 7/5 and separates nonincident closed bonds. A query accepts a
rational length or the exact symbol gap = (√401−1)/20.

At the gap the two tangent choices consistent with the ordered hands
give possible XBY cosines 0 and 8/9. The strict guard excludes both.
See validation/check_ring_square_bridge.py for exact coordinate checks.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from itertools import combinations

if __package__:
    from .ring_fan_gap import length_input
else:
    from ring_fan_gap import length_input


def scene(*, screen: bool = False) -> dict:
    """Emit UniversalStereo rows with a single ordinary parameter bond."""
    sites = list("BCXYUVA")
    edges = ["BX", "CX", "BY", "CY", "XU", "YV", "UA", "VA"]
    rows = [["bond", i, j, {"lower": "1", "upper": "1"}] for i, j in edges[:-1]]
    rows.append(["bond", "V", "A", {"lower": "47/50", "upper": "24/25"}])
    for center, tip, sign in (("X", "U", "negative"), ("Y", "V", "positive")):
        for i, j in combinations("BC" + tip, 2):
            rows.append(["bend", i, center, j, {"lower": "0", "upper": "0"}])
        rows.append(["hand", center, "B", "C", tip, sign])
    rows.append(["bend", "U", "A", "V", {"lower": "-1/20", "upper": "-1/20"}])
    rows.append(
        [
            "bend",
            "X",
            "B",
            "Y",
            {"lower": "0", "upper": "1/50", "openLeft": True, "openRight": True},
        ]
    )
    if screen:
        rows.append(
            ["bend", "X", "C", "Y", {"lower": "0", "upper": "1/50", "openRight": True}]
        )
        for i, j in ("XU", "YV"):
            rows.append(
                [
                    "bend",
                    i,
                    j,
                    "A",
                    {
                        "lower": "-1/2",
                        "upper": "-1/3",
                        "openLeft": True,
                        "openRight": True,
                    },
                ]
            )
        for i, j in combinations(sites, 2):
            if i + j not in edges and j + i not in edges:
                rows.append(["nonbond", i, j, {"lower": "7/5", "openLeft": True}])
        for left, right in combinations(edges, 2):
            if set(left).isdisjoint(right):
                rows.append(["disjoint", *left, *right])
    return {
        "sites": sites,
        "constraints": rows,
        "readouts": [],
        "parameters": [["V", "A"]],
    }


def feasible(r: F) -> bool:
    """The guard vanishes on the witness branch precisely at r²+r/10=1."""
    return F(47, 50) <= r <= F(24, 25) and 10 * r * r + r != 10


def main() -> None:
    cli = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    cli.add_argument(
        "--screen", action="store_true", help="add the 33 clearance and bend rows"
    )
    cli.add_argument("--length", help="rational VA length or gap")
    args = cli.parse_args()
    out = scene(screen=args.screen)
    if args.length == "gap":
        out["query"] = {"length": "(sqrt(401)-1)/20", "feasible": False}
    elif args.length is not None:
        try:
            r = length_input(args.length)
            out["query"] = {"length": str(r), "feasible": feasible(r)}
        except (ValueError, ZeroDivisionError) as exc:
            cli.error(str(exc))
    print(json.dumps(out))


if __name__ == "__main__":
    main()
