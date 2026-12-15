"""Check the proposed J15 and N16 refinements. Run with Python 3.10+ and assertions."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product


def edges(k):
    if k == 6:
        return list(combinations(range(6), 2))
    if k == 8:
        blocks = (range(4), range(4, 8))
        extra = [(0, 1), (1, 4), (0, 4)]
    elif k == 10:
        blocks = (range(4), range(4, 7), range(7, 10))
        extra = [(0, 4), (1, 4), (2, 4), (4, 7), (3, 7)]
    else:
        q = 2 * (k // 6)
        blocks = [(i % q, q + 2 * i, q + 2 * i + 1) for i in range((k - q) // 2)]
        cycle = list(range(q))
        if (3 * k - q) % 4 == 0:
            cycle.insert(1, q)
        extra = list(zip(cycle, cycle[1:] + cycle[:1]))
    return [e for group in blocks for e in combinations(group, 2)] + extra


def test_graphs():
    for k in range(6, 1001, 2):
        e = edges(k)
        degrees = Counter(i for edge in e for i in edge)
        assert set(degrees) == set(range(k))
        assert not any(i == j for i, j in e)
        assert len({d % 2 for d in degrees.values()}) == 1
        seen = {0}
        while True:
            more = {v for edge in e if seen.intersection(edge) for v in edge}
            if more == seen:
                break
            seen = more
        assert len(seen) == k
        expected = (4 * k + 2) // 3
        assert len(e) == {6: 15, 8: 15, 10: 17}.get(k, expected + (expected % 2 == 0))
        if k <= 18:
            # Triangle equations put 2a in {-1, 0, 1, 2}. Connectivity fixes parity.
            triangles = {tuple(sorted((u, v))) for u, v in e}
            assert all(
                any(
                    (i, j) in triangles and (i, l) in triangles and (j, l) in triangles
                    for i, j, l in (
                        tuple(sorted((v, a, b))) for a, b in combinations(range(k), 2)
                    )
                )
                for v in range(k)
            )
            for alphabet in [(0, 2), (-1, 1)]:
                solutions = {
                    a
                    for a in product(alphabet, repeat=k)
                    if sum(a) == 2 and all(a[i] + a[j] in (0, 2) for i, j in e)
                }
                assert solutions == (
                    {tuple(2 * int(i == j) for i in range(k)) for j in range(k)}
                    if 0 in alphabet
                    else set()
                )
    print("J15", "498 even sizes checked, full normalized edge test through 18")


def test_signed_sums():
    ntests = 0
    for n in range(1, 6):
        for w in combinations(range(1, 12), n):
            if (
                len({sum(ws) for m in range(n + 1) for ws in combinations(w, m)})
                != 2**n
            ):
                continue
            counts = defaultdict(Counter)
            for signs in product((-1, 0, 1), repeat=n):
                d = sum(c * x for c, x in zip(signs, w))
                if d > 0:
                    counts[d][sum(abs(c) for c in signs)] += 1
            for z in (
                Fraction(1, 10),
                Fraction(1, 4),
                Fraction(1, 3),
                Fraction(2, 5),
                Fraction(1, 2),
            ):
                rhs = sum(z**i for i in range(1, n + 1))
                for d, by_count in counts.items():
                    lhs = sum(num * z**s for s, num in by_count.items())
                    assert lhs <= rhs
                    assert (lhs == rhs) == (w == tuple(d * 2**i for i in range(n)))
                    ntests += 1
    assert ntests == 19915
    print("N16", ntests, "weighted-sum and equality checks")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test_graphs()
    test_signed_sums()
