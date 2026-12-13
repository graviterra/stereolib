"""Check minimum regular encodings and transitive equality in the binary case.

Enumerate all subgroups of the symmetric groups through degree five. For
each action, try every labelling of smaller width directly. The larger
examples use pairs of points with index 2*i + bit. Their two populations
choose one point of each pair and assign each chosen point mass 1/m.
No molecular readers, generated files or builds are needed.
"""

import sys
from collections import Counter
from functools import cache
from itertools import permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from regular_stereo_labels import prepare


@cache
def compose(g, h):
    return tuple(g[i] for i in h)


def generate(n, generators):
    """Adjoin generators by closing under successive right cosets."""
    group = {tuple(range(n))}
    for g in generators:
        if g in group:
            continue
        old = frontier = frozenset(group)
        while frontier:
            new = {compose(x, g) for x in frontier} - group
            frontier = {compose(x, y) for x in new for y in old}
            group.update(frontier)
    return frozenset(group)


def subgroups(n):
    symmetric = set(permutations(range(n)))
    trivial = generate(n, ())
    found, pending = {trivial}, [trivial]
    while pending:
        group = pending.pop()
        yield group
        candidates = symmetric - group
        while candidates:
            g = min(candidates)
            candidates.difference_update(compose(h, g) for h in group)
            larger = generate(n, (*group, g))
            if larger not in found:
                found.add(larger)
                pending.append(larger)


def check_encoding(n, generators, group):
    action = prepare(n, generators)
    assert action.group[0] == tuple(range(n))
    assert set(action.group) == group and len(action.group) == len(group)
    assert generate(n, action.generators) == group
    for g in action.generators:
        assert generate(n, set(action.generators) - {g}) < group
    assert len(action.labels) == n
    assert all(0 <= c < 1 << action.width for c in action.labels)
    assert action.words == tuple(
        tuple(action.labels[g.index(x)] for g in action.group) for x in range(n)
    )
    assert len(set(action.words)) == n
    return action


def small():
    totals = []
    for n in range(6):
        count = 0
        for group in subgroups(n):
            count += 1
            action = check_encoding(n, sorted(group), group)
            if len(group) > 1 and any(generate(n, [g]) == group for g in group):
                assert len(action.generators) == 1
            for b in range(action.width):
                for labels in product(range(1 << b), repeat=n):
                    # Using g instead of its inverse only permutes columns.
                    words = {tuple(labels[g[x]] for g in group) for x in range(n)}
                    assert len(words) < n
        totals.append(count)
    assert totals == [1, 1, 2, 6, 30, 156]
    print("Exhaustive minimum widths through degree five", totals, "total", sum(totals))


def boundaries():
    assert prepare(10000, ()).width == 14
    rotation = tuple(range(1, 256)) + (0,)
    assert prepare(256, (rotation,)).width == 1
    # The product of disjoint cycles generates the cyclic group of order six.
    a, b = (1, 0, 2, 3, 4), (0, 1, 3, 4, 2)
    action = check_encoding(5, (a, b, a, tuple(range(5))), generate(5, (a, b)))
    assert len(action.group) == 6 and len(action.generators) == 1
    # Each two-point orbit needs its own unordered pair of distinct colours.
    for copies, width in ((1, 1), (2, 2), (6, 2), (7, 3), (28, 3), (29, 4)):
        flip = tuple(i ^ 1 for i in range(2 * copies))
        assert prepare(2 * copies, (flip,)).width == width
    for n, gens in (
        (-1, ()),
        (2, ((0, 0),)),
        (2, ((True, 0),)),
        (2, ((1,),)),
        (7, ((1, 2, 3, 4, 5, 6, 0), (1, 0, 2, 3, 4, 5, 6))),
    ):
        try:
            prepare(n, gens)
        except ValueError as error:
            if n == 7:
                assert "max_order" in str(error)
        else:
            raise AssertionError((n, gens))


def linear(m, a):
    """Multiply by x modulo x²+x+1 or x³+x+1 in polynomial bit order."""
    modulus = {4: 0b111, 8: 0b1011}[m]
    return (a << 1) ^ (modulus if a & (m >> 1) else 0)


def lift(m, a, v):
    """Translate the pair index by a and flip the target pairs named by v."""
    return tuple(
        2 * (i ^ a) + (bit ^ ((v >> (i ^ a)) & 1)) for i in range(m) for bit in range(2)
    )


def quaternion_generators():
    """Two generators on eight points, with consecutive points paired."""
    return tuple(lift(4, a, 1 | (1 << linear(4, a))) for a in (1, 2))


def balanced_group(m):
    """Even flip vectors v with XOR of flipped indices equal to L(a)."""
    inverse = {linear(m, a): a for a in range(m)}
    assert len(inverse) == m and all(inverse[a] != a for a in range(1, m))
    group = set()
    for v in range(1 << m):
        if v.bit_count() % 2:
            continue
        syndrome = 0
        for i in range(m):
            if v >> i & 1:
                syndrome ^= i
        group.add(lift(m, inverse[syndrome], v))
    return group


def balanced(m):
    group = balanced_group(m)
    assert len(group) == 1 << (m - 1)
    assert {g[0] for g in group} == set(range(2 * m))
    if m == 4:
        i, j = generators = quaternion_generators()
        minus_one = tuple(x ^ 1 for x in range(8))
        assert compose(i, i) == compose(j, j) == minus_one
        assert compose(i, j) == compose(minus_one, compose(j, i))
    else:
        generators = sorted(group)
    assert check_encoding(2 * m, generators, group).width == 1

    # Products using both points of one pair vanish. Otherwise only the
    # specified bits matter, with a common factor m^(-t) for t draws.
    gap = Counter()
    for parity in (0, 1):
        orbit = Counter()
        for g in group:
            points = [g[2 * i + (parity if i == 0 else 0)] for i in range(m)]
            assert {p // 2 for p in points} == set(range(m))
            word = sum((p % 2) << (p // 2) for p in points)
            orbit[word] += 1
            for mask in range(1 << m):
                gap[mask, word & mask] += (-1) ** parity
        assert orbit == {w: 1 for w in range(1 << m) if w.bit_count() % 2 == parity}
    assert all(value == 0 for (mask, _), value in gap.items() if mask.bit_count() < m)
    assert all(gap[(1 << m) - 1, w] == (-1) ** w.bit_count() for w in range(1 << m))
    print("Transitive degree", 2 * m, "order", len(group), "first difference", m)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    small()
    boundaries()
    balanced(4)
    balanced(8)
