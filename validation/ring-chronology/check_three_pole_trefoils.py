"""Exact local knot census and extremal constructions for straight K(3,n)."""

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from short_ring_motion_name import hexagon_class
from six_vertex_ring_motion import gale_catalogue, minor, realize

BASE = (0, 1, 2)


def hexagons(choices):
    for a, b, c in permutations(choices, 3):
        if a < c:
            for u, v in ((1, 2), (2, 1)):
                yield (0, a, u, b, v, c)


def local_law():
    """Compare affine signs with an independent Cartesian reading of each ring."""
    counts = Counter()
    for mask, dual in gale_catalogue().items():
        xyz = realize(dual)
        hands = [
            hexagon_class(tuple(xyz[i] for i in c))[0] for c in hexagons((3, 4, 5))
        ]
        knotted = sum(hand != "unknot" for hand in hands)
        same_side = len({minor(mask, (*BASE, a)) for a in (3, 4, 5)}) == 1

        def precedes(a, b, mask=mask):
            frame = (a, *BASE)
            orientation = minor(mask, frame)
            delta = [
                orientation * minor(mask, (*frame[: i + 1], b, *frame[i + 2 :]))
                for i in BASE
            ]
            return sum(delta) > 0

        cyclic = same_side and precedes(3, 4) == precedes(4, 5) == precedes(5, 3)
        assert knotted == int(cyclic)
        counts[same_side, cyclic] += 1
    assert counts == {(False, False): 2160, (True, False): 936, (True, True): 24}
    print(
        "3,120 local K3,3 sign types, six independent polygon readings per type:",
        dict(counts),
    )


def regular_orders(n):
    """Three strict orders for the regular carousel, deleting one vertex if n is even."""
    m = n // 2
    full = list(range(2 * m + 1))
    orders = (
        full,
        full[m:] + full[:m],
        [v for i in reversed(range(m)) for v in (m + i + 1, i)] + [m],
    )
    return tuple(tuple(v for v in row if v < n) for row in orders)


def ternary_orders(k):
    words = list(product(range(3), repeat=k))
    return tuple(
        tuple(
            sorted(
                range(len(words)),
                key=lambda i: tuple((d - voter) % 3 for d in words[i]),
            )
        )
        for voter in BASE
    )


def cyclic_count(orders):
    n = len(orders[0])
    ranks = [{i: j for j, i in enumerate(o)} for o in orders]
    score = [
        sum(sum(r[a] < r[b] for r in ranks) >= 2 for b in range(n)) for a in range(n)
    ]
    return score, n * (n - 1) * (n - 2) // 6 - sum(d * (d - 1) // 2 for d in score)


def geometry(orders):
    n = len(orders[0])
    xyz = [(0, 0, 0), (1, 0, 0), (0, 1, 0)]
    for a in range(n):
        row = [v.index(a) + 1 for v in orders]
        xyz.append(tuple(Fraction(k, sum(row)) for k in (row[1], row[2], 1)))
    return xyz


def geometry_census(orders):
    xyz = geometry(orders)
    edges = [(i, a) for i in BASE for a in range(3, len(xyz))]
    embedded(xyz, edges)
    counts = Counter(
        hexagon_class(tuple(xyz[i] for i in c))[0] for c in hexagons(range(3, len(xyz)))
    )
    del counts["unknot"]
    return counts


def maximum(n):
    return n * (n * n - (1 if n % 2 else 4)) // 24


def weighted_inversions(p):
    return sum(j - i for j in range(len(p)) for i in range(j) if p[i] > p[j])


def witness_permutation(size, target):
    """Produce a permutation with the requested weighted inversion sum."""
    if size <= 4:
        return next(
            (p for p in permutations(range(size)) if weighted_inversions(p) == target),
            None,
        )
    maximum_old = (size - 1) * ((size - 1) ** 2 - 1) // 6
    maximum_new = size * (size**2 - 1) // 6
    if not 0 <= target <= maximum_new:
        return None
    flip = target > maximum_old
    p = (
        *witness_permutation(size - 1, maximum_new - target if flip else target),
        size - 1,
    )
    return tuple(size - 1 - i for i in p) if flip else p


def two_block_orders(lo, hi):
    a = len(lo)
    hi = tuple(a + x for x in hi)
    n = a + len(hi)
    interleave = [
        z for i in range(len(hi)) for z in ([hi[i], lo[i]] if i < a else [hi[i]])
    ]
    return tuple(range(n)), (*range(a, n), *range(a)), tuple(interleave)


def spectrum_checks():
    for n in range(1, 25):
        sizes = (n // 2, n - n // 2)
        attainable = []
        for size in sizes:
            witnesses = {}
            for t in range(size * (size**2 - 1) // 6 + 1):
                p = witness_permutation(size, t)
                if p is not None:
                    assert (
                        sorted(p) == list(range(size)) and weighted_inversions(p) == t
                    )
                    witnesses[t] = p
            attainable.append(witnesses)
        totals = {i + j for i in attainable[0] for j in attainable[1]}
        assert totals == set(range(maximum(n) + 1))
        if n <= 9:
            for lo, p in attainable[0].items():
                for hi, q in attainable[1].items():
                    orders = two_block_orders(p, q)
                    assert cyclic_count(orders)[1] == lo + hi
                    # Directly read the handed hexagons for every hand count through n=6.
                    if n <= 6:
                        c = geometry_census(orders)
                        assert c["left-trefoil"] == lo and c["right-trefoil"] == hi
    print(
        "All intermediate knot counts checked combinatorially through n=24 and by Cartesian hand readings through n=6."
    )


def main():
    local_law()
    spectrum_checks()
    for n in range(1, 42):
        orders = regular_orders(n)
        score, count = cyclic_count(orders)
        assert max(score) - min(score) <= 1 and count == maximum(n)
        if n <= 10:
            assert sum(geometry_census(orders).values()) == count
    for k in range(1, 5):
        n = 3**k
        orders = ternary_orders(k)
        score, count = cyclic_count(orders)
        assert len(set(score)) == 1 and count == maximum(n)
        if k <= 2:
            assert geometry_census(orders) == {"right-trefoil": count}
    for family, orders, hands in (
        ("ternary", ternary_orders(2), {"right-trefoil": 30}),
        ("carousel", regular_orders(9), {"right-trefoil": 20, "left-trefoil": 10}),
    ):
        saved = json.loads(
            (
                ROOT / "docs/papers/data/three-pole" / ("nine-" + family + ".json")
            ).read_text()
        )
        assert [tuple(map(Fraction, p)) for p in saved["xyz"]] == geometry(orders)
        assert saved["edges"] == [[a, b] for a in BASE for b in range(3, 12)]
        assert geometry_census(orders) == hands
    print(
        "Rational carousel geometry reaches the exact maximum through n=10 by direct knot reads."
    )
    print(
        "Ternary nine-apex drawing: 30 right-handed trefoils and no left-handed trefoils."
    )


if __name__ == "__main__":
    main()
