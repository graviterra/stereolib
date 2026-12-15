"""Reproduce the exact subdivided K3,3 witness in packing/upper.md.

The two equality identities are checked by polynomial interpolation over
the rationals. The paper derives the bonds and active contacts from them.
Outward integer intervals verify the strict inequalities independently of
the numerical search. No input files or third-party packages are needed.
"""

from __future__ import annotations

import json
from fractions import Fraction as F
from itertools import combinations, product

if __package__:
    from . import ring_packing_lower as p
else:
    import ring_packing_lower as p

Point = tuple[p.Interval, p.Interval, p.Interval]
Pair = tuple[int, int]
CONTACTS = frozenset({(0, 1), (0, 2), (3, 5), (2, 6), (4, 6)})
# Row-major M_01, M_02, M_10, ..., M_22. The central M_00 is explicit.
DIRECTIONS = (
    (0, 0, -1),
    (0, 0, -1),
    (0, 0, 1),
    (0, 1, 0),
    (1, -1, 0),
    (0, 0, 1),
    (0, 1, 0),
    (-1, -1, 0),
)


def require(ok: bool, msg: str) -> None:
    if not ok:
        raise ValueError(msg)


def identities() -> None:
    """Verify exact rational identities before specializing at the radical."""
    require(4751**2 - 4 * 81 * 276 == 13**2 * 133033, "root discriminant")
    # Multiply through by (4U)^3. Degrees in w and t are at most 6 and 3.
    # These 7 x 4 distinct rational nodes therefore establish the identities.
    for w in map(F, range(7)):
        u = F(8, 3) + w / 2
        y = 1 - (1 + w) ** 2 / (4 * u)
        b = w + y - 1
        h, d = (1 - w) / 4, 1 - u / 4
        for t in (F(0), F(1), F(2), F(92, 27)):
            v = t - (t + w) ** 2 / (4 * u)
            c = (1 + w) * (t + w) / (4 * u) - w
            n = (t - w) / 4
            det = y * v * d + 2 * c * h * n - y * n * n - v * h * h - d * c * c
            require(
                det == -(t - w**2) * (27 * t - 92) / (24 * (3 * w + 16)),
                "Gram determinant identity",
            )
            if t == F(92, 27):
                polynomial = 81 * w**4 - 4751 * w**2 + 276
                require(
                    y * c * c - b * b * v
                    == 65 * polynomial / (972 * (3 * w + 16) ** 2),
                    "cross distance identity",
                )


def dot(x: Point, y: Point) -> p.Interval:
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def sub(x: Point, y: Point) -> Point:
    return x[0] - y[0], x[1] - y[1], x[2] - y[2]


def mul(x: Point, t: p.Interval) -> Point:
    return x[0] * t, x[1] * t, x[2] * t


def lift(x: Point, y: Point, direction: tuple[int, int, int]) -> Point:
    """Project onto the perpendicular plane, scale to radius and add midpoint."""
    axis = sub(x, y)
    span = dot(axis, axis)
    d = p.number(direction[0]), p.number(direction[1]), p.number(direction[2])
    normal = sub(d, mul(axis, dot(d, axis) / span))
    radius2 = p.ONE - span / p.FOUR
    require(radius2.lo > 0, "degenerate bridge circle")
    offset = mul(normal, (radius2 / dot(normal, normal)).sqrt())
    # (x + y)/2 = x - axis/2
    return sub(x, sub(mul(axis, p.ONE / p.TWO), offset))


def witness() -> list[Point]:
    """P0,P1,P2,Q0,Q1,Q2 followed by Mij in row-major order."""
    w, u, t = p.W, p.U, p.T
    z, one = p.ZERO, p.ONE
    r = u.sqrt()
    a, k = (one + w) / (p.TWO * r), (t + w) / (p.TWO * r)
    y = (one - a * a).sqrt()
    v = (t - k * k).sqrt()
    b = (w - a * a) / y
    x = (one - a * a - b * b).sqrt()
    n = (t - w) / (p.FOUR * v)
    m = ((one - w) / p.FOUR - b * n) / x
    require(min(b.lo, (a * k - w).lo, m.lo) > 0, "positive branches")
    sites = [
        (z, z, z),
        (x, b, a),
        (z - x, b, a),
        (z, z, r),
        (z, v, r - k),
        (z, z - y, r - a),
        (z - m, n, r / p.TWO),
    ]
    for k, direction in enumerate(DIRECTIONS, 1):
        i, j = divmod(k, 3)
        sites.append(lift(sites[i], sites[3 + j], direction))
    return sites


def check(sites: list[Point]) -> dict[str, int]:
    """Check the strict comparisons and check consistency with the exact incidences."""
    require(len(sites) == 15, "need all 15 sites")
    bonds: set[Pair] = set()
    bends: set[Pair] = set()
    pairs = {}
    for i, j in combinations(range(15), 2):
        diff = sub(sites[i], sites[j])
        pairs[i, j] = dot(diff, diff)
    for k, (i, j) in enumerate(product(range(3), range(3, 6)), start=6):
        bonds.update(((i, k), (j, k)))
        bends.add((i, j))
        span = p.U if (i == 0) == (j == 3) else p.L
        gap = pairs[i, j] - span
        require(gap.lo <= 0 <= gap.hi, f"wrong bridge span {(i, j)}")
    for i in range(6):
        neighbors = sorted(k for j, k in bonds if j == i)
        bends.update(combinations(neighbors, 2))
    # Interval overlap checks consistency only. Exact equalities follow from
    # identities() and the derivation in the paper.
    for pair in bonds | CONTACTS:
        value = pairs[pair]
        require(value.lo <= p.SCALE <= value.hi, f"missing unit pair {pair}")
    other = pairs.keys() - bonds - CONTACTS
    for pair in other:
        require(pairs[pair].lo * 1000 > 1051 * p.SCALE, f"short pair {pair}")
    for pair in bends:
        require(pairs[pair].hi * 10000 < 39994 * p.SCALE, f"straight bend {pair}")
    return {
        "unit_bonds": len(bonds),
        "nonbonded_contacts": len(CONTACTS),
        "other_nonbonded_pairs": len(other),
        "bends": len(bends),
        "scale": p.SCALE,
        "delta_lower": (p.W / p.FOUR).lo,
        "delta_upper": (p.W / p.FOUR).hi,
        "other_squared_distance_lower": min(pairs[e].lo for e in other),
        "bend_squared_span_upper": max(pairs[e].hi for e in bends),
    }


if __name__ == "__main__":
    identities()
    print(json.dumps(check(witness()), indent=2))
