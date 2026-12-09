"""Separate the 28 labelled straight-edge components of graph6 EJ~w with geometric invariants.

Use --witnesses-only for an independent LOWER bound with just three integer
drawings, their reflections and graph automorphisms. The default additionally
compares the readings at all 3,120 regular Gale order types with the wall solver.
No completeness of the Jones polynomial for knots in general is assumed.
"""

import argparse
import sys
from collections import defaultdict
from itertools import combinations, count, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import (
    SingularProjection,
    cross,
    crossing_sum,
    dot,
    embedded,
    sub,
)
from short_ring_motion_name import hexagon_class, small_knot

V = tuple(range(6))
# K5 on 1,...,5, plus the length-two path 4--0--5 parallel to the edge 4--5.
EDGES = frozenset((*combinations(range(1, 6), 2), (0, 4), (0, 5)))
HEXAGONS = tuple((0, 5, *p, 4) for p in permutations((1, 2, 3)))
TRIANGLES = ((0, 4, 5), (1, 2, 3))
SEEDS = (
    ((-1, 1, 2), (-1, 0, 2), (2, -2, -2), (-2, 0, 0), (-1, 0, -1), (0, -1, -2)),
    ((-2, 1, 2), (-2, 2, 0), (-1, 1, 2), (2, -1, -1), (-1, 1, -1), (2, 0, -1)),
    ((-2, -1, -2), (2, 0, 0), (-1, 2, 0), (-2, -2, 2), (1, -2, 2), (2, 1, 2)),
)


def sign(x):
    return (x > 0) - (x < 0)


def orient(p, i, j, k, l):
    return dot(sub(p[j], p[i]), cross(sub(p[k], p[i]), sub(p[l], p[i])))


def k5_sign(p):
    """Majority of signed cofactors of the five homogeneous point columns.

    Along an embedded motion, at most one cofactor vanishes: otherwise three
    vertices are collinear. At a zero, the coplanar quartet has Radon partition
    1+3; a 2+2 split would cross its two diagonals, both present in K5.
    Hence its majority sign persists. Rank cannot drop to three, since K5 is
    not planar. Fixed labels and ambient orientation set the global convention.
    """
    base = tuple(range(1, 6))
    return sign(
        sum((-1) ** j * sign(orient(p, *(base[:j] + base[j + 1 :]))) for j in range(5))
    )


def triangle_link(p):
    """Algebraic intersection with the oriented disk 0,4,5, for uniform inputs."""
    a, b, c = TRIANGLES[0]
    u, v, w = TRIANGLES[1]
    total = 0
    for i, j in ((u, v), (v, w), (w, u)):
        d, e = orient(p, a, b, c, i), orient(p, a, b, c, j)
        co = [sign(orient(p, i, j, k, l)) for k, l in ((a, b), (b, c), (c, a))]
        if not d or not e or 0 in co:
            raise ValueError("use a regular representative for this triangle-disk test")
        if d * e < 0 and len(set(co)) == 1:
            total += sign(e)
    return total


def fingerprint(p):
    return (
        k5_sign(p),
        triangle_link(p),
        tuple(hexagon_class([p[i] for i in c]) for c in HEXAGONS),
    )


def diagram_link(p):
    a, b = ([p[i] for i in t] for t in TRIANGLES)
    for k in count():
        for i in range(-k, k + 1):
            for j in range(-k, k + 1):
                if max(abs(i), abs(j)) != k:
                    continue
                try:
                    return crossing_sum(a, b, (i, j)) // 2
                except SingularProjection:
                    continue
    raise AssertionError("unreachable")


def witnesses():
    # No six-point generator, chamber labels or connectivity graph used here.
    results = set()
    for seed in SEEDS:
        for p in permutations((1, 2, 3)):
            for h in ((4, 5), (5, 4)):
                for sg in (1, -1):
                    xyz = tuple(
                        (sg * x, y, z) for x, y, z in (seed[i] for i in (0, *p, *h))
                    )
                    embedded(xyz, EDGES)
                    f = fingerprint(xyz)
                    assert diagram_link(xyz) == f[1]
                    assert tuple(
                        small_knot([xyz[i] for i in c]) for c in HEXAGONS
                    ) == tuple(k for k, _ in f[2])
                    results.add(f)
    assert len(results) == 28
    # Describe all 28 explicitly in terms of human-readable features.
    trivial = {
        (g, l) for g, l, cycles in results if all(k == "unknot" for k, _ in cycles)
    }
    assert trivial == {(-1, -1), (-1, 0), (1, 0), (1, 1)}
    knotted = set()
    for g, l, cycles in results:
        hit = [(i, k, c) for i, (k, c) in enumerate(cycles) if k != "unknot"]
        if hit:
            assert len(hit) == 1 and l == -g
            knotted.add(hit[0])
    assert knotted == {
        (i, k, c)
        for i in range(6)
        for k in ("left-trefoil", "right-trefoil")
        for c in (-1, 1)
    }
    plain = {(g, l, tuple(k for k, _ in cycles)) for g, l, cycles in results}
    assert len(plain) == 16
    return results


def census(results):
    from six_vertex_ring_motion import component_labels, gale_catalogue, realize

    c = component_labels(EDGES, frozenset())
    seen = defaultdict(set)
    for m, z in gale_catalogue().items():
        p = realize(z)
        seen[c[m]].add(fingerprint(p))
    assert len(c) == 3120 and len(seen) == 28
    assert all(len(fs) == 1 for fs in seen.values())
    assert set.union(*seen.values()) == results
    print(
        "All 3,120 regular geometric realizations agree with the 28 chamber components."
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witnesses-only", action="store_true")
    args = parser.parse_args()
    readings = witnesses()
    print(
        "Three lattice drawings establish at least 28 labelled classes: four with unknotted circuits, twenty-four with one trefoil."
    )
    print(
        "Replacing the six rooted hexagon components with ordinary knot types distinguishes only 16."
    )
    if not args.witnesses_only:
        census(readings)
