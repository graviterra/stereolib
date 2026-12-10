"""Replay the three-pole classifier and compare it to exact Cartesian controls.

By default this checks all labelled chambers through four same-side apices,
independently checks the six-site case by the earlier Gale wall computation,
and tests rational Cartesian paths. --extended adds the five-apex chamber BFS.
"""

import sys
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from six_vertex_ring_motion import QUADS, component_labels, gale_catalogue, realize
from three_pole_ring_motion import (
    cartesian,
    census,
    colour_name,
    component,
    component_count,
    majority,
    neighbors,
    one_side_name,
    path_to_canonical,
    votes,
)

BASE = ((0, 0, 0), (1, 0, 0), (0, 1, 0))


@cache
def names_on(labels):
    os = tuple(permutations(labels))
    return frozenset(one_side_name(t) for t in product(os, repeat=3))


def chambers_and_orbits(n):
    os = tuple(permutations(range(n)))
    frequencies = Counter()
    for triple in product(os, repeat=3):
        normal = one_side_name(triple)
        assert one_side_name(normal) == normal
        assert majority(triple) == majority(normal)
        frequencies[normal] += 1
        for step in neighbors(triple):
            assert one_side_name(step) == normal
    sizes, fibres = census(n)
    assert sizes == Counter(frequencies.values())
    assert fibres == Counter(majority(t) for t in frequencies)
    assert component_count(n) == len(frequencies)
    assert sum(size * num for size, num in sizes.items()) == factorial(n) ** 3
    return (len(frequencies), *colour_counts(("C",) * 3, ("C",) * n))


def colour_counts(bc, ac):
    n = len(ac)
    mirror = {}
    count = 0
    for sides in product((-1, 1), repeat=n):
        members = [
            tuple(i for i, s in enumerate(sides) if s == sign) for sign in (-1, 1)
        ]
        for names in product(*(names_on(ids) for ids in members)):
            count += 1
            name = colour_name((sides, names), bc, ac)
            refl = colour_name(
                (tuple(-s for s in sides), tuple(reversed(names))),
                bc,
                ac,
            )
            assert mirror.setdefault(name, refl) == refl
    assert all(mirror[v] == k for k, v in mirror.items())
    fixed = sum(k == v for k, v in mirror.items())
    return count, len(mirror), fixed, (len(mirror) - fixed) // 2


def as_stars(aps):
    edges = [(i, j) for i in range(3) for j in range(3, 3 + len(aps))]
    try:
        embedded(BASE + tuple(aps), edges)
    except ValueError:
        return False
    return True


def test_geometry():
    # Exhaust every weak comparison of two rows. Moving the second apex
    # across the base plane removes any interaction of their spokes.
    a = cartesian(BASE, 1, (4, 4, 4))
    expected = Counter()
    for diff in product((-1, 0, 1), repeat=3):
        for side in (-1, 1):
            b = cartesian(BASE, side, tuple(4 + x for x in diff))
            valid = as_stars((a, b))
            assert valid == (side < 0 or sorted(diff)[1] != 0)
            try:
                component(BASE, (a, b))
            except ValueError:
                assert not valid
            else:
                assert valid
            expected[side, valid] += 1
    assert expected[1, True] == 14 and expected[-1, True] == 27
    # Explicit cyclic obstruction: same majority and same local sides.
    c = (0, 1, 2)
    d = (1, 2, 0)
    e = (2, 0, 1)

    def aps(orders):
        return tuple(
            cartesian(BASE, 1, tuple(1 + o.index(i) for o in orders)) for i in range(3)
        )

    x, y = (c, d, e), (c, e, d)
    assert majority(x) == majority(y) and component(BASE, aps(x)) != component(
        BASE, aps(y)
    )
    assert not list(neighbors(x)) and not list(neighbors(y))
    rng = Random(87316)
    for n in (2, 3, 4, 8, 26):
        for _ in range(10):
            side = tuple(rng.choice((-1, 1)) for _ in range(n))
            orders = [rng.sample(range(n), n) for _ in range(3)]
            scores = [tuple(1 + o.index(i) for o in orders) for i in range(n)]
            vertices = tuple(
                cartesian(BASE, s, p) for s, p in zip(side, scores, strict=True)
            )
            target = path_to_canonical(BASE, vertices, 1)
            normal = component(BASE, vertices)
            assert path_to_canonical(BASE, vertices, 0) == vertices
            assert votes(BASE, vertices) == (side, tuple(scores))
            target_scores = votes(BASE, target)[1]
            for i, j in combinations(range(n), 2):
                if side[i] != side[j]:
                    continue
                # At least two signed differences keep the same nonzero sign
                # for the entire affine segment in scores, including weak endpoints.
                signs = [
                    (
                        scores[i][k] - scores[j][k],
                        target_scores[i][k] - target_scores[j][k],
                    )
                    for k in range(3)
                ]
                assert any(
                    sum(h * a > 0 and h * b > 0 for a, b in signs) >= 2 for h in (-1, 1)
                )
            for t in (Fraction(1, 4), Fraction(2, 3), 1):
                mid = path_to_canonical(BASE, vertices, t)
                assert component(BASE, mid) == normal
                if n <= 8:
                    assert as_stars(mid)

            # Proper affine map to a tilted triangle and relabellings of the sites.
            def affine(p):
                x0, x1, x2 = p
                return 4 + 2 * x0 + x1, 7 + x0 + 3 * x1 + x2, -2 + x1 + 3 * x2

            assert (
                component(tuple(map(affine, BASE)), tuple(map(affine, vertices)))
                == normal
            )
            bc = ("C", "C", "13C")
            ac = tuple(rng.choice(("C", "13C")) for _ in range(n))
            key = colour_name(normal, bc, ac)
            perm = rng.sample(range(n), n)
            for q in permutations(range(3)):
                permuted = component(
                    tuple(BASE[i] for i in q), tuple(vertices[i] for i in perm)
                )
                assert (
                    colour_name(
                        permuted, tuple(bc[i] for i in q), tuple(ac[i] for i in perm)
                    )
                    == key
                )
    # Equal scores on several different comparisons are allowed when every
    # affected pair agrees in two other coordinates.
    pts = tuple(
        cartesian(BASE, 1, r) for r in ((1, 1, 1), (1, 2, 2), (3, 2, 3), (4, 4, 3))
    )
    assert as_stars(pts)
    assert all(
        component(BASE, path_to_canonical(BASE, pts, t)) == component(BASE, pts)
        for t in (0, Fraction(3, 7), 1)
    )


def gale_control():
    edges = frozenset((i, j) for i in range(3) for j in (3, 4, 5))
    fixed = frozenset(QUADS.index((0, 1, 2, i)) for i in (3, 4, 5))
    ref = component_labels(edges, fixed)
    mapping = {}
    for mask, dual in gale_catalogue().items():
        p = realize(dual)
        value = component(p[:3], p[3:])
        assert mapping.setdefault(ref[mask], value) == value
    assert len(mapping) == len(set(mapping.values())) == 48
    print(
        "All 3,120 six-site sign patterns agree with the independent constrained Gale solver (48 classes)."
    )


def main(extended=False):
    expected = [
        (1, 1, 1, 1, 0),
        (1, 2, 1, 1, 0),
        (2, 6, 2, 2, 0),
        (18, 48, 4, 2, 1),
        (408, 984, 13, 3, 5),
    ]
    for n, row in enumerate(expected):
        value = chambers_and_orbits(n)
        assert value == row
        print(
            n, "one side / all sides / unnumbered / self-mirror / mirror pairs", *value
        )
    counts = (1, 1, 2, 18, 408, 18840, 1522800, 196565040)
    assert all(component_count(n) == t for n, t in enumerate(counts))
    if extended:
        s, f = census(5)
        assert sum(s.values()) == sum(f.values()) == counts[5]
        print("All 1,728,000 five-apex chambers checked by BFS.")
    assert sum(comb(4, k) * counts[k] * counts[4 - k] for k in range(5)) == 984
    for bc, ac, expect in (
        (("C",) * 3, ("13C", "C", "C", "C"), (984, 38, 10, 14)),
        (("13C", "C", "C"), ("C",) * 4, (984, 21, 3, 9)),
        (("C",) * 3, ("13C", "13C", "C", "C"), (984, 52, 16, 18)),
    ):
        assert colour_counts(bc, ac) == expect
    test_geometry()
    gale_control()
    print(
        "Score interpolation, exact Cartesian spoke contacts, site renumberings and terminal counts through seven same-side apices passed."
    )


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    main(parser.parse_args().extended)
