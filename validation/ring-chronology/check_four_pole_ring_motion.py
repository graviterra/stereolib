"""Feasibility, motion and mirror counts for three apices inside a shared tetrahedron."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from four_pole_ring_motion import component, low_pair

BASE = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
CORNERS = frozenset(range(4))
PAIRS = tuple(combinations(range(4), 2))


def low_exponent(v):
    order = sorted(range(4), key=v.__getitem__)
    return tuple(sorted(order[:2])) if v[order[1]] < v[order[2]] else None


def coordinates(rows):
    pts = []
    for row in rows:
        w = [Fraction(2) ** i for i in row]
        pts.append(tuple(x / sum(w) for x in w[1:]))
    return tuple(pts)


def orbit(signature, sign):
    low = {(0, 1): signature[0], (1, 2): signature[1], (0, 2): signature[2]}
    values = []
    for p in permutations(range(4)):
        hand = sign * (-1) ** sum(i > j for i, j in combinations(p, 2))
        for q in permutations(range(3)):
            vector = []
            for i, j in combinations(q, 2):
                s = set(low[min(i, j), max(i, j)])
                if i > j:
                    s = CORNERS - s
                vector.append(tuple(sorted(p[v] for v in s)))
            values.append((hand, tuple(vector)))
    return min(values)


def main():
    # Low two / high two is independent of normalizing either row.
    for v in product((-1, 0, 1), repeat=4):
        positive = tuple(Fraction(2) ** i for i in v)
        a, b = coordinates(((0, 0, 0, 0), v))
        try:
            embedded(BASE + (a, b), [(i, j) for i in range(4) for j in (4, 5)])
        except ValueError:
            assert low_exponent(v) is None
            try:
                low_pair((1,) * 4, positive)
            except ValueError:
                pass
            else:
                raise AssertionError("contact admitted")
        else:
            assert low_pair((1,) * 4, positive) == low_exponent(v)
    # Generate grids for log b/a = v, log c/b = w; adding a constant
    # to a row leaves the low pair unchanged, so fix its last entry to zero.
    grid = [(*p, 0) for p in product(range(-3, 4), repeat=3)]
    options = [(v, low_exponent(v)) for v in grid if low_exponent(v) is not None]
    witnesses = {}
    for v, p in options:
        for w, q in options:
            u = tuple(x + y for x, y in zip(v, w, strict=True))
            r = low_exponent(u)
            if r is not None:
                witnesses.setdefault((p, q, r), ((0, 0, 0, 0), v, u))
    possible = set()
    for p, q, r in product(PAIRS, repeat=3):
        # A coordinate low in both factors stays below any coordinate high
        # in both when the factors are added in logarithmic coordinates.
        if any(
            a not in r and d in r
            for a in set(p) & set(q)
            for d in CORNERS - set(p) - set(q)
        ):
            continue
        possible.add((p, q, r))
    assert set(witnesses) == possible and len(witnesses) == 138
    assert Counter(len(set(p) & set(q)) for p, q, r in witnesses) == {
        0: 36,
        1: 96,
        2: 6,
    }
    assert ((0, 1), (0, 1), (2, 3)) not in witnesses
    mirror = {}
    for (p, q, r), rows in witnesses.items():
        xyz = coordinates(rows)
        assert component(BASE, xyz) == (1, (p, r, q))
        embedded(BASE + xyz, [(i, j) for i in range(4) for j in (4, 5, 6)])
        for sign in (1, -1):
            k = orbit((p, q, r), sign)
            m = orbit((p, q, r), -sign)
            assert mirror.setdefault(k, m) == m
    assert len(mirror) == 5 and sum(k == v for k, v in mirror.items()) == 1
    assert all(mirror[v] == k for k, v in mirror.items())
    print(
        "81 two-apex weak-order tests against Cartesian segments; all 138 feasible triple profiles realized."
    )
    print(
        "K4,3 with the three four-coordinate apices strict: 276 labelled components, 5 unnumbered, 1 self-mirror and 2 mirror pairs."
    )


if __name__ == "__main__":
    main()
