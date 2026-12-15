"""Check a spatial packing certificate for a graph of two-bond unit bridges.

Input JSON has five required fields. "scale" is a positive integer. "junctions" lists
integer triples divided by scale. Each "bridges" entry [i,j,[x,y,z]] connects
distinct zero-based junctions through a new private site. The scaled triple
is a trial point projected onto the circle of possible sites. Parallel entries
give distinct sites. "delta" bounds |cos(theta)+1/3| at every private site.
"clearance_squared" (>= 1) lower-bounds every nonbonded squared distance.
Optional "junction_delta" bounds the same error at every pair of bonds at
each junction. Bounds are integers or rational strings. The graph comes from
the file.

All bends must be noncollinear. Nonincident unit bonds cannot intersect:
the two endpoints nearest an intersection would be at most one unit apart,
with equality only at coincident midpoints on the same line, forcing a site
collision. This checks one drawing. A rejected certificate leaves the graph's
feasibility open. No energetic or chemical stability assumptions are tested.
"""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from typing import Any

Vector = tuple[F, F, F]
ZERO = (F(0), F(0), F(0))


def dot(x: Vector, y: Vector) -> F:
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def sub(x: Vector, y: Vector) -> Vector:
    return x[0] - y[0], x[1] - y[1], x[2] - y[2]


def mul(x: Vector, t: F) -> Vector:
    return x[0] * t, x[1] * t, x[2] * t


@dataclass(frozen=True)
class Site:
    """The exact point base + direction * sqrt(radical)."""

    base: Vector
    direction: Vector = ZERO
    radical: F = F(0)


def bridge(x: Vector, y: Vector, trial: Vector) -> tuple[Site, F]:
    axis = sub(x, y)
    span = dot(axis, axis)
    if not 0 < span < 4:
        raise ValueError("bridge needs a span strictly between zero and two")
    mid = sub(x, mul(axis, F(1, 2)))
    offset = sub(trial, mid)
    normal = sub(offset, mul(axis, dot(offset, axis) / span))
    norm2 = dot(normal, normal)
    if not norm2:
        raise ValueError("trial lies on the bridge axis")
    # The radial contribution 1 - span/4 complements the axial span/4.
    return Site(mid, normal, (1 - span / 4) / norm2), abs(F(4, 3) - span / 2)


def sign(x: F) -> int:
    return (x > 0) - (x < 0)


def quadratic_sign(a: F, b: F, r: F) -> int:
    """Sign of a + b sqrt(r) for r >= 0, including dependent radicals."""
    if not r or not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a * a - b * b * r)


def compare_squared(x: Site, y: Site, bound: F) -> int:
    """Sign of ||x-y||² - bound by at most two sign-aware squarings."""
    p = sub(x.base, y.base)
    u, v = x.direction, y.direction
    r, s = x.radical, y.radical
    # Write the difference as A + B sqrt(s), with A and B in Q(sqrt(r)).
    a = dot(p, p) + r * dot(u, u) + s * dot(v, v) - bound
    b = 2 * dot(p, u)
    c = -2 * dot(p, v)
    d = -2 * dot(u, v)
    left = quadratic_sign(a, b, r)
    right = quadratic_sign(c, d, r) if s else 0
    if not left or not right or left == right:
        return left or right
    # Opposite signs. Compare A² with s B², preserving the sign of A.
    return left * quadratic_sign(
        a * a + b * b * r - s * (c * c + d * d * r),
        2 * (a * b - s * c * d),
        r,
    )


def rational(value: Any) -> F:
    if type(value) not in (int, str):
        raise ValueError("expected integer or rational string")
    try:
        return F(value)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational bound") from exc


def point(row: Any, scale: int) -> Vector:
    if (
        not isinstance(row, list)
        or len(row) != 3
        or any(type(i) is not int for i in row)
    ):
        raise ValueError("expected a triple of integers")
    return F(row[0], scale), F(row[1], scale), F(row[2], scale)


def audit(data: dict[str, Any]) -> dict[str, Any]:
    fields = {"junctions", "bridges", "scale", "delta", "clearance_squared"}
    if not isinstance(data, dict) or set(data) - {"junction_delta"} != fields:
        raise ValueError(
            "expected " + ", ".join(sorted(fields)) + ", with optional junction_delta"
        )
    scale = data["scale"]
    if type(scale) is not int or scale < 1:
        raise ValueError("scale must be a positive integer")
    delta = rational(data["delta"])
    junction_delta = (
        rational(data["junction_delta"]) if "junction_delta" in data else None
    )
    if junction_delta is not None and junction_delta < 0:
        raise ValueError("expected junction_delta >= 0")
    clearance = rational(data["clearance_squared"])
    if delta < 0 or clearance < 1:
        raise ValueError("expected delta >= 0 and clearance_squared >= 1")
    if not all(isinstance(data[key], list) for key in ("junctions", "bridges")):
        raise ValueError("junctions and bridges must be lists")

    sites = [Site(point(row, scale)) for row in data["junctions"]]
    n = len(sites)
    adjacent: list[set[int]] = [set() for _ in sites]
    worst = F(0)
    for k, edge in enumerate(data["bridges"], n):
        if not isinstance(edge, list) or len(edge) != 3:
            raise ValueError("expected [i,j,trial]")
        i, j, trial = edge
        if not all(type(v) is int and 0 <= v < n for v in (i, j)) or i == j:
            raise ValueError("expected distinct junctions in range")
        site, error = bridge(sites[i].base, sites[j].base, point(trial, scale))
        if error > delta:
            raise ValueError(f"bridge site {k} exceeds cosine tolerance")
        worst = max(worst, error)
        sites.append(site)
        adjacent.append({i, j})
        adjacent[i].add(k)
        adjacent[j].add(k)

    bonds = nonbonds = contacts = junction_bends = 0
    for i, j in combinations(range(len(sites)), 2):
        if j in adjacent[i]:
            if compare_squared(sites[i], sites[j], F(1)):
                raise ValueError(f"bond {i},{j} is not unit length")
            bonds += 1
            continue
        comparison = compare_squared(sites[i], sites[j], clearance)
        if comparison < 0:
            raise ValueError(f"nonbonded pair {i},{j} violates clearance")
        contacts += comparison == 0
        nonbonds += 1
        shared = adjacent[i] & adjacent[j]
        if shared:
            if compare_squared(sites[i], sites[j], F(4)) >= 0:
                raise ValueError(f"straight bend between {i},{j}")
            if i >= n:
                # Both ends are private sites. Parallel paths can share both
                # anchors, in which case the same span controls two bends.
                junction_bends += len(shared)
                if junction_delta is not None:
                    lo = F(8, 3) - 2 * junction_delta
                    hi = F(8, 3) + 2 * junction_delta
                    if (
                        compare_squared(sites[i], sites[j], lo) < 0
                        or compare_squared(sites[i], sites[j], hi) > 0
                    ):
                        raise ValueError(
                            f"junction bend between {i},{j} exceeds cosine tolerance"
                        )
    return {
        "status": "verified",
        "junctions": n,
        "bridges": len(sites) - n,
        "sites": len(sites),
        "unit_bonds": bonds,
        "nonbonded_pairs": nonbonds,
        "clearance_squared": str(clearance),
        "pairs_at_clearance": contacts,
        "delta": str(delta),
        "junction_bends": junction_bends,
        "junction_delta": str(junction_delta) if junction_delta is not None else None,
        "max_bridge_abs_cosine_error": str(worst),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(audit(json.loads(args.input.read_text())), indent=2))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
