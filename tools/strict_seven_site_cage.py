"""Motion of K4,3 with all seven sites constrained.

Four base points form a tetrahedron, three apices lie strictly inside it,
and no base point lies in the plane of the three apices. An optional H
on each base site can restore its strictly interior four-ligand geometry.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from four_pole_ring_motion import det, weights


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def _direction(i, j):
    return tuple(int(k == j) - int(k == i) for k in range(4))


def plane_chart(partition):
    """Planar basis, two projection coordinates, and the finite forbidden slopes."""
    levels = [i in partition for i in range(4)]
    dirs = [
        _direction(i, j) for i, j in combinations(range(4), 2) if levels[i] == levels[j]
    ]
    u, v = dirs[:2]
    a, b = next(
        (i, j) for i, j in combinations(range(4), 2) if u[i] * v[j] != u[j] * v[i]
    )
    den = u[a] * v[b] - u[b] * v[a]

    def plane_xy(q):
        return (
            (q[a] * v[b] - q[b] * v[a]) / Fraction(den),
            (u[a] * q[b] - u[b] * q[a]) / Fraction(den),
        )

    cuts = tuple(sorted(x / y for x, y in map(plane_xy, dirs[1:])))
    return u, v, plane_xy, cuts


def from_weights(hand, rows):
    """Complete fixed-label signature for three positive rows in barycentric coordinates."""
    if (
        len(rows) != 3
        or hand not in (-1, 1)
        or any(len(row) != 4 or min(row) <= 0 for row in rows)
    ):
        raise ValueError(
            "expected three positive four-coordinate rows and a tetrahedron hand"
        )
    heights = [
        (-1) ** i * det(*(tuple(row[j] for j in range(4) if j != i) for row in rows))
        for i in range(4)
    ]
    if not all(heights):
        raise ValueError(
            "a base site is coplanar with the apices, or the apices are collinear"
        )
    partition = tuple(i for i in range(4) if heights[i] * heights[0] > 0)
    _, _, plane_xy, cuts = plane_chart(partition)
    plane = []
    for row in rows:
        r = tuple(Fraction(x * abs(h)) for x, h in zip(row, heights, strict=True))
        plane.append(tuple(x / sum(r) for x in r))
    xy = tuple(plane_xy(_sub(p, plane[0])) for p in plane)
    order = tuple(sorted(range(3), key=lambda i: xy[i][1]))
    slopes = []
    for a, b in ((order[0], order[1]), (order[0], order[2]), (order[1], order[2])):
        dx, dy = _sub(xy[b], xy[a])
        if not dy or dx / dy in cuts:
            raise ValueError("two straight spokes intersect or overlap")
        slopes.append(dx / dy)
    if slopes[0] == slopes[2]:
        raise ValueError("three collinear apices")
    sense = 1 if slopes[0] < slopes[2] else -1
    bands = tuple(sum(h < s for h in cuts) for s in slopes)
    return hand, partition, order, sense, bands


def component(base, apices):
    return from_weights(*weights(base, apices))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "record", type=Path, help="JSON with four base sites and three apices"
    )
    r = json.loads(parser.parse_args().record.read_text())
    print(json.dumps(component(r["base"], r["apices"])))
