"""Recover an ideal C72H144 shape including handedness from 216 noisy sites.

With --decode read a JSON array of 216 integer xyz triples in units of
10^-12 angstrom. The promise is a single ideal lift structure, transformed
by a common translation and proper rotation, with arbitrary permutation
and up to 193705251076 ticks Euclidean error at each site. The result is
the least lift word under rotations and complemented reversals. A valid
return does not certify membership of arbitrary data in the family.

With no arguments verify the exact geometry and error margins. This is
a statement about these ideal structures, independent of stability.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Sequence
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from typing import Any

if __package__:
    from . import ring_unlabelled_audit as u
    from .ring_handed_audit import proper
else:
    import ring_unlabelled_audit as u
    from ring_handed_audit import proper

r = u.r
check = u.check
TICKS = u.TICKS
ERROR = 193705251076
HIGH = 78 * (TICKS // 10)
Pose = Sequence[Sequence[int]]
Vector = tuple[int, int, int]


def distances(p: Pose) -> u.Matrix:
    check(isinstance(p, (list, tuple)) and len(p) == 216, "expected 216 sites")
    check(
        all(
            isinstance(v, (list, tuple))
            and len(v) == 3
            and all(type(x) is int for x in v)
            for v in p
        ),
        "expected integer xyz triples",
    )
    d = [[0] * 216 for _ in u.ATOMS]
    for i, j in combinations(u.ATOMS, 2):
        x, y, z = p[i]
        a, b, c = p[j]
        d[i][j] = d[j][i] = isqrt((x - a) ** 2 + (y - b) ** 2 + (z - c) ** 2)
    return d


def lift_residue(maxima: list[int]) -> int | None:
    """Low roles 1 and 3 force the global minimum to have odd role.

    On that parity only role 5 can exceed HIGH. Every sign change
    produces such an observation, even at the full error budget.
    """
    check(len(maxima) == 72, "expected 72 maxima")
    parity = maxima.index(min(maxima)) % 2
    residues = {i % 6 for i in range(parity, 72, 2) if maxima[i] > HIGH}
    check(len(residues) <= 1, "inconsistent lift phases")
    return residues.pop() if residues else None


def block_sum(p: Pose, block: u.Block) -> Vector:
    a, b, c = (p[i] for i in block)
    return (a[0] + b[0] + c[0], a[1] + b[1] + c[1], a[2] + b[2] + c[2])


def volume(a: Vector, b: Vector, c: Vector, x: Vector) -> int:
    """Scalar triple product of B-A, C-A, X-A, using block sums."""

    def minus(v: Vector) -> Vector:
        return v[0] - a[0], v[1] - a[1], v[2] - a[2]

    i, j, k = minus(b)
    l, m, n = minus(c)
    s, t, w = minus(x)
    return (j * n - k * m) * s + (k * l - i * n) * t + (i * m - j * l) * w


def read_lifts(sums: list[Vector], residue: int) -> int:
    """Reversing the recovered cycle reverses and complements the word."""
    word = 0
    for j in range(12):
        i = residue + 6 * j
        a, b, c = (sums[(i + k) % 72] for k in (3, 27, 51))
        v = volume(a, b, c, sums[i])
        check(v != 0, "coplanar lift")
        word |= int(v > 0) << j
    return word


def decode(p: Pose) -> int:
    d = distances(p)
    blocks = u.recover_cycle(d, u.recover_blocks(d))
    maxima = [
        max(d[a][b] for a, b in product(block, blocks[(i + 6) % 72]))
        for i, block in enumerate(blocks)
    ]
    undirected = u.read_roles(maxima)
    residue = lift_residue(maxima)
    if residue is None:
        check(undirected == 0, "missing transition")
        return proper(0)
    word = read_lifts([block_sum(p, b) for b in blocks], residue)
    check(u.canonical(word) == undirected, "inconsistent distances and handedness")
    return proper(word)


def exact_sum(p: r.Frame, i: int) -> r.Point:
    a, b, c = (p[j] for j in u.block(i))
    return r.plus(r.plus(a, b), c)


def check_volumes() -> None:
    # The unlabelled audit checks transport of every lift separately.
    # The anchors are planar role-2 blocks and their sums never change.
    base = r.ideal(0)
    den = 3 * r.DEN
    for bit in (0, 1):
        for j in range(12):
            p = r.ideal(bit << j) if bit else base
            i = 6 * j + 5
            x = exact_sum(p, i)
            for direction in (1, -1):
                anchors = [(i + direction * k) % 72 for k in (3, 27, 51)]
                a, b, c = (exact_sum(p, k) for k in anchors)
                for k, y in zip(anchors, (a, b, c), strict=True):
                    check(
                        k % 6 == 2 and y == exact_sum(base, k) and y[2] == r.ZERO,
                        "anchor plane",
                    )
                for y, bound in zip((b, c, x), (26, 26, 4), strict=True):
                    check(
                        u.compare(r.squared(a, y), r.constant((bound * den) ** 2)) < 0,
                        "barycenter length",
                    )
                v = r.dot(r.cross(r.minus(b, a), r.minus(c, a)), r.minus(x, a))
                expected = direction * (2 * bit - 1)
                check(
                    u.compare(r.scale(expected, v), r.constant(600 * den**3)) > 0,
                    "barycenter orientation",
                )


def audit() -> dict[str, Any]:
    # A pair can move by at most twice the per-site error. Integer
    # square root adds strictly less than one tick to this bound.
    report = u.audit()
    check(2 * ERROR + 1 <= u.ERROR, "distance rounding")
    margin = 39 * (TICKS // 100)
    check(u.ERROR < margin, "pair margin")
    floors = report["role_maxima_floor_ticks"]
    low = max(max(floors[i]) for i in (1, 3)) + 1 + margin
    even = min(min(floors[i]) for i in (0, 2, 4)) - margin
    check(low < even and low < HIGH < floors[5][1] - margin, "role margins")
    check(proper(0) == proper(u.MASK), "constant word")
    check_volumes()
    # Each barycenter has displacement <= ERROR. Each difference can
    # therefore change by <0.39 angstrom. Expand all seven terms of
    # the determinant difference and bound each by the product of norms.
    bound = 39 * 100**2 * (26 * 26 + 2 * 26 * 4) + 39**2 * 100 * (26 + 26 + 4) + 39**3
    check(bound < 360 * 100**3, "orientation error")
    return {
        "model": "Ideal C72H144 lift family under translations, proper rotations and arbitrary relabelling",
        "sites": 216,
        "proper_classes": len({proper(w) for w in range(4096)}),
        "ticks_per_angstrom": TICKS,
        "euclidean_error_ticks_per_site": ERROR,
        "pair_error_ticks_including_floor": 2 * ERROR + 1,
        "barycenter_orientations_checked": 48,
        "absolute_determinant_lower_bound_angstrom_cubed": 600,
        "determinant_error_bound_millionths_angstrom_cubed": bound,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--decode", type=Path)
    args = parser.parse_args()
    try:
        result = (
            audit()
            if args.decode is None
            else {"representative": decode(json.loads(args.decode.read_text()))}
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))
