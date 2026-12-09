"""Independent upper certificate for the 28 labelled EJ~w straight-edge components.

Replays Cartesian paths, without calling a Gale realization, wall, or component
solver. Six labelled uniform points in 3D have at most 3,120 oriented affine
order types. A direct barycentric parametrization, independent of Gale duality,
proves each type has connected realization space. Check a specimen of each.
"""

import csv
import gzip
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd
from pathlib import Path

from check_diether_diamond_symmetries import verify_path
from check_six_vertex_28_invariants import (
    EDGES,
    V,
    embedded,
    fingerprint,
    orient,
    witnesses,
)

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/six-vertex-motion"
QUADS = tuple(combinations(V, 4))


def all_barycentric_words():
    # Let x and y be barycentric coordinates of vertices 4,5 in the
    # tetrahedron 0,1,2,3. alpha=sign(x), and the ratios y_i/x_i are ordered.
    # Positive weights t_i must make both sum(alpha_i*t_i) and
    # sum(alpha_i*t_i*r_i) positive. The report proves this feasibility test.
    out = set()
    for alpha in product((-1, 1), repeat=4):
        for order in permutations(range(4)):
            for k in range(5):
                positive = any(alpha[i] == 1 for i in order[k:])
                pair = any(
                    alpha[i] == 1 and alpha[j] == -1
                    for m, i in enumerate(order[:k])
                    for j in order[:m]
                )
                if positive or pair:
                    out.update((s, alpha, order, k) for s in (-1, 1))
    assert [sum(row[0] == 1 and row[-1] == k for row in out) for k in range(5)] == [
        360,
        336,
        312,
        288,
        264,
    ]
    return out


def barycentric_word(p):
    q = tuple(range(4))
    d = orient(p, *q)

    def numerators(j):
        return [orient(p, *(q[:i] + (j,) + q[i + 1 :])) for i in range(4)]

    x, y = numerators(4), numerators(5)
    r = [Fraction(b, a) for a, b in zip(x, y, strict=True)]
    assert len(set(r)) == 4 and all(r)
    return (
        1 if d > 0 else -1,
        tuple(1 if a * d > 0 else -1 for a in x),
        tuple(sorted(range(4), key=r.__getitem__)),
        sum(v < 0 for v in r),
    )


def scaled_chart(p, q):
    # Map common tetrahedron q to 0,e1,e2,sgn(D)e3. This affine map has
    # positive determinant 1/abs(D), including when the source tetrahedron
    # has negative orientation. Return unbounded integer numerators.
    d = orient(p, *q)
    sg = 1 if d > 0 else -1
    assert d
    rows = []
    for j in V:
        cols = [orient(p, *(q[:i] + (j,) + q[i + 1 :])) for i in (1, 2, 3)]
        rows.append([sg * cols[0], sg * cols[1], cols[2]])
    return rows, abs(d), sg


def main():
    pts = {}
    with gzip.open(DATA / "ej28-realizations.tsv.gz", "rt") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            m = int(row["mask"])
            p = tuple(tuple(int(row[f"{a}{j}"]) for a in "xyz") for j in V)
            dets = [orient(p, *q) for q in QUADS]
            assert (
                all(dets)
                and m == sum((v > 0) << i for i, v in enumerate(dets))
                and m not in pts
            )
            embedded(p, EDGES)
            pts[m] = p
    observed = {barycentric_word(p) for p in pts.values()}
    assert observed == all_barycentric_words() and len(pts) == len(observed) == 3120
    root = {m: m for m in pts}

    def find(x):
        while root[x] != x:
            root[x] = root[root[x]]
            x = root[x]
        return x

    n = leaves = 0
    with gzip.open(DATA / "ej28-forest.tsv.gz", "rt") as f:
        for row in csv.DictReader(f, delimiter="\t"):
            m = int(row["source_mask"])
            k = int(row["target_mask"])
            q = tuple(map(int, row["common_tetrahedron"]))
            assert q in QUADS and find(m) != find(k)
            a, d, s = scaled_chart(pts[m], q)
            b, e, t = scaled_chart(pts[k], q)
            assert s == t
            g = gcd(d, e)
            a = [[v * (e // g) for v in p] for p in a]
            b = [[v * (d // g) for v in p] for p in b]
            assert all(a[j] == b[j] for j in q)
            leaves += verify_path(a, b, EDGES)
            root[find(m)] = find(k)
            n += 1
    reps = {find(m) for m in pts}
    assert n == 3092 and len(reps) == 28
    assert {fingerprint(pts[r]) for r in reps} == witnesses()
    print(
        f"All {len(pts)} independently signed lattice representatives have {n} certified paths in {len(reps)} trees."
    )
    print(
        f"{66 * n:,} closed-interval bond-pair checks, {leaves:,} terminal certificates; 28 distinct geometric readings on the roots."
    )


if __name__ == "__main__":
    main()
