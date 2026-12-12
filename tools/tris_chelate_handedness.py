"""Read a tris(bidentate) donor frame from JSON and evaluate its handedness.

Input: {"metal":[x,y,z],"chelates":[[donor1,donor2], ...]} (three pairs).
Optional "backbones" supplies the two carbon positions on each of three
N-C-C-N paths in the same ring order, for the lowercase ring conformations.
Use Cartesian positions in one right-handed orthonormal frame and consistent
length units. Finite decimals are evaluated exactly. The input registration
must give the two donor atoms of each actual chelate. Interpretation as an
octahedral metal descriptor presupposes that chemistry and a resolved pose.
"""
import argparse
import json
import sys
from decimal import Decimal
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def _point(values):
    if not isinstance(values, list) or len(values) != 3:
        raise ValueError("give each Cartesian point as three numbers")
    if any(isinstance(x, bool) or not isinstance(x, (int, Decimal, Fraction)) for x in values):
        raise ValueError("coordinates must be finite JSON numbers")
    return tuple(Fraction(x) for x in values)


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _cross(a, b):
    x, y, z = a
    p, q, r = b
    return y * r - z * q, z * p - x * r, x * q - y * p


def _lines(pairs, origin, occupied):
    if not isinstance(pairs, list) or len(pairs) != 3:
        raise ValueError("expected three pairs of positions for the three rings")
    lines = []
    for pair in pairs:
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError("each line needs two atomic positions")
        a, b = map(_point, pair)
        if a == b or a in occupied or b in occupied:
            raise ValueError("all atomic positions must be distinct")
        occupied.update((a, b))
        u = tuple(x + y - 2*m for x, y, m in zip(a, b, origin, strict=True))
        lines.append((u, _sub(a, b)))
    return lines


def _skew(first, second):
    u, d = first
    v, e = second
    return _dot(d, e) * _dot(_cross(d, e), _sub(u, v))


def report(data):
    if not isinstance(data, dict) or set(data) not in (
        {"metal", "chelates"}, {"metal", "chelates", "backbones"}
    ):
        raise ValueError("expected metal and chelates, with optional backbones")
    origin = _point(data["metal"])
    occupied = {origin}
    donors = _lines(data["chelates"], origin, occupied)
    sums = [u for u, _ in donors]
    normal = _cross(_sub(sums[1], sums[0]), _sub(sums[2], sums[0]))
    h = sum(_dot(d, normal) * _dot(d, _cross(normal, u)) for u, d in donors)
    skew = [_skew(a, b) for a, b in combinations(donors, 2)]
    if all(t > 0 for t in skew):
        reading = "Delta"
    elif all(t < 0 for t in skew):
        reading = "Lambda"
    else:
        reading = None
    result = {"skew_scores_12_13_23": list(map(str, skew)), "H": str(h),
              "unanimous_skew_line_reading": reading}
    if "backbones" in data:
        carbons = _lines(data["backbones"], origin, occupied)
        rings = [_skew(a, b) for a, b in zip(donors, carbons, strict=True)]
        result["ring_skew_scores"] = list(map(str, rings))
        result["ring_readings"] = ["delta" if t > 0 else "lambda" if t < 0 else None for t in rings]
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path, nargs="?")
    args = parser.parse_args()
    try:
        raw = args.input.read_text() if args.input else sys.stdin.read()
        print(json.dumps(report(json.loads(raw, parse_float=Decimal))))
    except (ValueError, OverflowError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
