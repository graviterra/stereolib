#!/usr/bin/env python3
"""Verify the unbounded projection obstruction using integer plane coordinates."""

from __future__ import annotations

import argparse
import json
from itertools import pairwise

# x + y sqrt(-8), scaled by D. The third coordinate is in units of
# sqrt(2/3) perpendicular to that plane. These checks use no cage code.
D = 2 * 3**6


def direction(j):
    x, y = D, 0
    for _ in range(abs(j)):
        assert not (x - 8 * y) % 3 and not (x + y) % 3
        x, y = (x - 8 * y) // 3, (x + y) // 3
    return x, -y if j < 0 else y


def turns(w):
    return [j - i for i, j in pairwise(w)]


def word(m, repair=None):
    if repair is None:
        return [
            p
            for j in range(6)
            for _ in range(m)
            for p in ((j, j + 1) if j % 2 == 0 else (j + 1, j))
        ]
    a = 5 + 11 * repair
    return ([0, 1] * m + [2, 1] * a + [0, 1] * 8 + [0, -1] * (m - a - 8)) * 3


def coordinates(w):
    x = y = 0
    points = []
    extended = [w[1], *w, w[-2]]
    for i, j in enumerate(extended[1:]):
        a, b = direction(extended[i])
        u, v = direction(j)
        points.extend(((x, y, 1), (x + (a - u) // 2, y + (b - v) // 2, 0), (x, y, -1)))
        x += u
        y += v
    return points


def dist(p, q):
    x, y, z = (a - b for a, b in zip(p, q, strict=True))
    return 3 * (x * x + 8 * y * y) + 2 * D * D * z * z


def verify(points, w):
    """Check every pair within 12 rungs, use a proved projection bound farther out."""
    n = len(w) + 1
    assert len(points) == 3 * n and len(set(points)) == 3 * n
    assert set(w) <= {-1, 0, 1, 2}
    assert set(turns(w)) <= {-1, 1}
    assert all(len(set(w[i : i + 14])) <= 3 for i in range(n - 1))
    unit = 3 * D * D
    minimum = 100 * unit
    # The stronger separation for distant pairs is checked directly
    # for local segments by exact squared distances up to 12 rungs.
    for i in range(n):
        A, X, B = points[3 * i : 3 * i + 3]
        assert dist(A, X) == dist(B, X) == unit and dist(A, B) == 8 * unit // 3
        if 0 < i < n - 1:
            p, q = points[3 * i - 3], points[3 * i + 3]
            assert dist(p, q) == 8 * unit // 3
            determinant = (p[0] - A[0]) * (q[1] - A[1]) - (p[1] - A[1]) * (q[0] - A[0])
            assert (1 if determinant < 0 else -1) == w[i] - w[i - 1]
        for j in range(i + 1, min(i + 13, n)):
            C, Y, E = points[3 * j : 3 * j + 3]
            if j == i + 1:
                assert dist(A, C) == dist(B, E) == unit
                assert {dist(X, C), dist(A, Y), dist(X, E), dist(Y, B)} == {
                    8 * unit // 3
                }
            minimum = min(
                minimum,
                *(
                    dist(p, q)
                    for p in (A, X, B)
                    for q in (C, Y, E)
                    if j != i + 1 or (p, q) not in ((A, C), (B, E))
                ),
            )
    assert minimum >= unit
    return minimum


def check(k):
    m = 11 * (k + 2)
    w = word(m)
    intended = turns(w)
    assert set(intended) == {-1, 1}
    points = coordinates(w)
    i, j = 10 * m // 11, 10 * m + 12 * m // 11
    assert points[3 * i] == points[3 * j] and points[3 * i + 2] == points[3 * j + 2]
    union = set()
    sizes = []
    for r in range(k + 1):
        repaired = word(m, r)
        changes = {
            i
            for i, (a, b) in enumerate(zip(intended, turns(repaired), strict=True), 1)
            if a != b
        }
        assert changes and changes.isdisjoint(union)
        union.update(changes)
        sizes.append(len(changes))
        minimum = verify(coordinates(repaired), repaired)
        assert minimum == 3 * D * D
    return {
        "k": k,
        "n_carbons": len(points),
        "n_assigned": len(intended),
        "collision": [i, j],
        "disjoint_repairs": len(sizes),
        "changed_per_repair": sorted(set(sizes)),
        "min_nonbonded_squared": 1,
    }


def direct(points):
    """All pairs, independent of the short-span bounds."""
    return min(dist(p, q) for i, p in enumerate(points) for q in points[:i])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", type=int, nargs="*", default=[0, 1, 5, 10, 20])
    args = parser.parse_args()
    if not __debug__ or min(args.k) < 0:
        parser.error("Requires enabled assertions and nonnegative k")
    assert direct(coordinates(word(22, 0))) == 3 * D * D
    print(json.dumps([check(k) for k in args.k], indent=2))


if __name__ == "__main__":
    main()
