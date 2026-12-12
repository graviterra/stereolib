"""Decompose rational mean depths into a mixture of joint integer lifts.

Read one JSON record from a file or stdin. For example:
{"step":2,"residues":[0,1,0],"means":[0,"1/3",0],
 "edges":[[0,1,-1,1],[1,2,-1,1],[2,0,0,0]],"anchors":[[0,0]]}

Heights at vertex i must equal residues[i] modulo the common positive integer
step. Each directed edge [u,v,lower,upper] bounds height[v]-height[u], with
inclusive integer endpoints of the specified residue difference. Optional
anchors [i,h] fix the absolute integer height at i. Means are JSON integers
or quoted rational numbers (e.g. "1/3", "-0.2"). The output lists exact
positive weights and joint integer heights, in increasing threshold order.
"""
import argparse
import json
import sys
from fractions import Fraction
from itertools import pairwise
from math import floor
from pathlib import Path


def _rational(value: object) -> Fraction:
    if type(value) is not int and not isinstance(value, str):
        raise ValueError("each mean must be an integer or a quoted rational number")
    try:
        return Fraction(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"invalid rational mean {value!r}") from exc


def _integer_rows(rows: object, width: int, label: str) -> list:
    if not isinstance(rows, list) or any(
        not isinstance(row, (list, tuple)) or len(row) != width
        or any(type(x) is not int for x in row) for row in rows
    ):
        raise ValueError(f"{label} must be a list of {width}-integer rows")
    return rows


def decompose(data: dict) -> dict:
    """Return at most one more joint lift than there are registered vertices."""
    required = {"step", "residues", "means", "edges"}
    if not isinstance(data, dict) or set(data) not in (required, required | {"anchors"}):
        raise ValueError("expected step, residues, means, edges and optional anchors")
    step, residues = data["step"], data["residues"]
    if type(step) is not int or step <= 0:
        raise ValueError("step must be a positive integer")
    if not isinstance(residues, list) or any(type(p) is not int for p in residues):
        raise ValueError("residues must be a list of integers")
    if not isinstance(data["means"], list) or len(data["means"]) != len(residues):
        raise ValueError("give one rational mean per residue")
    means = [_rational(value) for value in data["means"]]
    n = len(means)
    edges = _integer_rows(data["edges"], 4, "edges")
    for u, v, lo, hi in edges:
        if not (0 <= u < n and 0 <= v < n and lo <= hi):
            raise ValueError("edge needs valid endpoints and ordered bounds")
        residue = residues[v] - residues[u]
        if (lo - residue) % step or (hi - residue) % step:
            raise ValueError("both edge bounds must be aligned with its residue difference")
        if not lo <= means[v] - means[u] <= hi:
            raise ValueError("mean difference outside edge bounds")
    anchors = _integer_rows(data.get("anchors", []), 2, "anchors")
    for v, h in anchors:
        if not (0 <= v < n and means[v] == h and (h - residues[v]) % step == 0):
            raise ValueError("anchor must match its registered vertex, mean and residue")

    scaled = [(t - p) / step for t, p in zip(means, residues, strict=True)]
    cuts = sorted({Fraction(0), Fraction(1), *(1 - (s % 1) for s in scaled)})
    mixture = []
    recovered = [Fraction(0) for _ in means]
    for left, right in pairwise(cuts):
        # Both endpoints of every scaled difference bound are integers.
        # Applying the same shifted floor to both vertices preserves the bound.
        heights = [p + step*floor(s + left) for p, s in zip(residues, scaled, strict=True)]
        if (any((h-p) % step for h, p in zip(heights, residues, strict=True))
                or any(not lo <= heights[v]-heights[u] <= hi for u, v, lo, hi in edges)
                or any(heights[v] != h for v, h in anchors)):
            raise ArithmeticError("constructed lift violates a registered constraint")
        weight = right - left
        for i, h in enumerate(heights):
            recovered[i] += weight*h
        mixture.append({"weight": str(weight), "heights": heights})
    if recovered != means:
        raise ArithmeticError("mixture fails to recover the registered means")
    return {"mixture": mixture}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input", nargs="?", type=Path)
    args = parser.parse_args()
    try:
        raw = args.input.read_text() if args.input else sys.stdin.read()
        print(json.dumps(decompose(json.loads(raw))))
    except (ValueError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
