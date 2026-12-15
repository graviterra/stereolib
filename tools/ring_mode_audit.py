"""Mean squared-distance profiles of cyclic polygons, with exact rationals.

v[d] is the mean of |p[i+d] - p[i]|² over origins i, including v[0]=0.
Use --lags 0 2 1 1 1 2 for an example with unavoidable crossings.
The PSD and crossing tests concern the averaged table, without requiring
that any individual bond or bend has a prescribed value. Gram rank can
exceed three. A positive full-Gram gap is not a clearance guarantee in
three dimensions.

With --chair-report, replay the six-ring RDKit output from
ring_chair_audit.py. A rational orthogonal circulant map applied to one
coordinate preserves every lag mean exactly, generally changing both
bonds and bends. These alternative geometries have not been optimized.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from typing import Any

Point = tuple[F, ...]
Pose = list[Point]
Profile = tuple[F, ...]
Report = dict[str, Any]
ZERO = F(0)
ONE = F(1)


def squared(a: Point, b: Point) -> F:
    return sum(((x - y) ** 2 for x, y in zip(a, b, strict=True)), ZERO)


def profile(p: Pose) -> Profile:
    n = len(p)
    return tuple(
        sum((squared(x, p[(i + d) % n]) for i, x in enumerate(p)), ZERO) / n
        for d in range(n)
    )


def centered(v: Profile) -> list[list[F]]:
    n = len(v)
    if n < 3 or v[0] != 0 or any(v[i] != v[-i] for i in range(n)):
        raise ValueError(
            "expected a symmetric cyclic profile of length at least 3 with v[0] = 0"
        )
    m = sum(v, ZERO) / n
    return [[(m - v[i - j]) / 2 for j in range(n)] for i in range(n)]


def gram_rank(v: Profile) -> int | None:
    """Symmetric Schur elimination. None certifies a non-PSD matrix."""
    g = centered(v)
    rank = 0
    for k, row in enumerate(g):
        pivot = row[k]
        if pivot < 0:
            return None
        if not pivot:
            if any(row[k + 1 :]):
                return None
            continue
        rank += 1
        for i in range(k + 1, len(g)):
            u = row[i] / pivot
            for j in range(i, len(g)):
                g[i][j] -= u * row[j]
    return rank


def lag_gap(v: Profile, d: int) -> tuple[F, F]:
    """Minimum squared gap and first-edge parameter in the full Gram model.

    Convexity and reversal symmetry give an optimum at (u,1-u).
    The quadratic is a(1-u)² + b u² + 2 c u(1-u).
    """
    a, b, c = v[d + 1], v[d - 1], v[d] - v[1]
    if min(a, b) <= c:
        return (a, ZERO) if a <= b else (b, ONE)
    denom = a + b - 2 * c
    return (a * b - c * c) / denom, (a - c) / denom


def classify(v: Profile) -> Report:
    rank = gram_rank(v)
    result: Report = {"lags": list(map(str, v)), "circulant_rank": rank}
    if rank is None:
        result["class"] = "not_psd"
        return result
    for d in range(1, len(v)):
        if not v[d]:
            result.update({"class": "repeated_vertices", "period": d})
            return result
    gaps = []
    for d in range(2, len(v) // 2 + 1):
        gap, u = lag_gap(v, d)
        if gap < 0:
            raise ArithmeticError("negative gap after PSD check")
        if not gap:
            return {
                **result,
                "class": "forced_crossing",
                "edge_offset": d,
                "parameters": [str(u), str(1 - u)],
            }
        gaps.append(gap)
    return {
        **result,
        "class": "no_forced_crossing",
        "minimum_full_gram_gap_squared": str(min(gaps)) if gaps else None,
    }


def segment_gap(a: Point, b: Point, c: Point, d: Point) -> F:
    """Exact 3D (or higher) distance squared by corners, sides and interior."""

    def minus(x: Point, y: Point) -> Point:
        return tuple(j - k for j, k in zip(x, y, strict=True))

    def dot(x: Point, y: Point) -> F:
        return sum((j * k for j, k in zip(x, y, strict=True)), ZERO)

    def clip(x: F) -> F:
        return min(ONE, max(ZERO, x))

    x, u, v = minus(a, c), minus(b, a), minus(c, d)
    xx, uu, vv = dot(x, x), dot(u, u), dot(v, v)
    uv, xu, xv = dot(u, v), dot(x, u), dot(x, v)
    if not uu or not vv:
        raise ValueError("zero-length bond")
    trials = []
    for i in [ZERO, ONE]:
        trials.extend([(i, clip(-(xv + i * uv) / vv)), (clip(-(xu + i * uv) / uu), i)])
    det = uu * vv - uv**2
    if det:
        s, t = (xv * uv - xu * vv) / det, (xu * uv - xv * uu) / det
        if 0 <= s <= 1 and 0 <= t <= 1:
            trials.append((s, t))
    return min(
        xx + uu * s * s + vv * t * t + 2 * (xu * s + xv * t + uv * s * t)
        for s, t in trials
    )


def inspect(p: Pose) -> Report:
    n = len(p)
    if len(set(p)) != n or n < 4:
        raise ValueError("expected at least four distinct sites")
    gaps = [
        segment_gap(p[i], p[(i + 1) % n], p[j], p[(j + 1) % n])
        for i, j in combinations(range(n), 2)
        if 1 < j - i < n - 1
    ]
    if min(gaps) <= 0:
        raise ArithmeticError("intersecting nonincident bonds")
    bonds = [squared(p[i - 1], x) for i, x in enumerate(p)]
    angles = []
    for i in range(n):
        a, b = bonds[i], bonds[(i + 1) % n]
        c = squared(p[i - 1], p[(i + 1) % n])
        if (a + b - c) ** 2 >= 4 * a * b:
            raise ArithmeticError("collinear corner")
        cos = float(a + b - c) / (2 * math.sqrt(float(a * b)))
        angles.append(math.degrees(math.acos(max(-1.0, min(1.0, cos)))))
    return {
        "minimum_nonincident_gap_squared": str(min(gaps)),
        "bond_length_range": [math.sqrt(float(x)) for x in (min(bonds), max(bonds))],
        "bend_range_deg": [min(angles), max(angles)],
    }


def diamond() -> Report:
    p = [(0, 0, 0), (1, 1, 1), (0, 2, 2), (1, 3, 3), (0, 4, 4)]
    frames = [
        [tuple(F(v) for v in x) for x in p + tail]
        for tail in [
            [
                (-1, 3, 5),
                (0, 2, 6),
                (1, 1, 5),
                (0, 0, 4),
                (1, -1, 3),
                (0, -2, 2),
                (-1, -1, 1),
            ],
            [
                (-1, 3, 5),
                (-2, 2, 4),
                (-3, 3, 3),
                (-4, 2, 2),
                (-3, 1, 1),
                (-2, 2, 0),
                (-1, 1, -1),
            ],
        ]
    ]
    v = profile(frames[0])
    views = []
    for pose in frames:
        if profile(pose) != v:
            raise ArithmeticError("mean lag disagreement")
        for i, x in enumerate(pose):
            if squared(x, pose[i - 1]) != 3 or squared(x, pose[i - 2]) != 8:
                raise ArithmeticError("bond or angle mismatch")
        histogram = Counter(int(squared(x, pose[i - 4])) for i, x in enumerate(pose))
        views.append(
            {
                **inspect(pose),
                "lag_four_histogram": dict(sorted(histogram.items())),
                "xyz": [list(map(int, x)) for x in pose],
            }
        )
    if views[0]["lag_four_histogram"] == views[1]["lag_four_histogram"]:
        raise ArithmeticError("missing distinction")
    return {
        "scope": "Two carbon skeletons, no hydrogen or nonbonded constraints",
        "profile": classify(v),
        "poses": views,
    }


def cayley(p: Pose, t: F) -> Pose:
    """Rotate only the y column. K = shift minus inverse shift has K³ = −3K."""
    if len(p) != 6 or any(len(x) != 3 for x in p):
        raise ValueError("expected six xyz coordinates")

    def skew(x: list[F]) -> list[F]:
        return [x[(i + 1) % 6] - x[i - 1] for i in range(6)]

    y = [x[1] for x in p]
    z = skew(y)
    w = skew(z)
    return [
        (a, b + 2 * t * (z[i] + t * w[i]) / (1 + 3 * t * t), c)
        for i, (a, b, c) in enumerate(p)
    ]


def rotate_control(p: Pose) -> Report:
    t = F(1, 200)
    other = cayley(p, t)
    v = profile(p)
    if profile(other) != v or cayley(other, -t) != p:
        raise ArithmeticError("orthogonal phase check failed")

    def bond_multiset(x: Pose) -> list[F]:
        return sorted(squared(x[i - 1], u) for i, u in enumerate(x))

    if bond_multiset(p) == bond_multiset(other):
        raise ValueError("chosen transform preserves the measured bond multiset")
    return {
        "original": inspect(p),
        "transformed": inspect(other),
        "cayley_parameter": str(t),
        "same_profile": classify(v),
        "changed_bond_multiset": True,
    }


def controls(data: Report) -> Report:
    panel = data["cyclohexane"]
    fields = panel["fields"]
    if (
        not isinstance(fields, dict)
        or not fields
        or not all(isinstance(v, dict) and v for v in fields.values())
    ):
        raise ValueError(
            "expected a nonempty mapping of force fields to nonempty seed records"
        )
    return {
        name: {
            seed: rotate_control(
                [tuple(F(v) for v in x) for x in record["carbon_xyz_angstrom"]]
            )
            for seed, record in seeds.items()
        }
        for name, seeds in fields.items()
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lags", nargs="+", action="append")
    parser.add_argument("--chair-report", type=Path)
    args = parser.parse_args()
    try:
        out: Report = {}
        if args.lags:
            out["profiles"] = [classify(tuple(F(z) for z in v)) for v in args.lags]
        if args.chair_report:
            out["controls"] = controls(
                json.loads(args.chair_report.read_text(), parse_float=F)
            )
        if not out:
            out = {
                "diamond": diamond(),
                "profiles": [
                    classify(tuple(F(z) for z in v))
                    for v in [
                        (0, 2, 1, 1, 1, 2),
                        (0, 1, 0, 1),
                        (0, 1, 3, 1),
                        (0, 1, 1, 1, 1, 1, 1),
                    ]
                ],
            }
        output = json.dumps(out, indent=2, allow_nan=False)
    except (ValueError, ArithmeticError, OSError, TypeError, KeyError) as e:
        parser.error(str(e))
    print(output)


if __name__ == "__main__":
    main()
