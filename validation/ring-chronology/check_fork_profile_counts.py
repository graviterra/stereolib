"""Exact daughter-relation populations and four-terminal projection collision bounds."""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb


def advance(groups):
    """Group distinct profiles by (number of words, number of self-mirror words)."""
    result = Counter()
    for (n, a), copies in groups.items():
        for count, achiral in ((n, a), (n - a, n - a), (n * n - 2 * n + a, 0)):
            if count:
                result[count, achiral] += copies
        if copies > 1:
            result[2 * n * n, 0] += comb(copies, 2)
        for (m, b), others in groups.items():
            if (n, a) < (m, b):
                result[2 * n * m, 0] += copies * others
    return result


def mirror(word):
    return tuple(1 - bit for bit in reversed(word))


@cache
def profile(word):
    if len(word) == 1:
        return ()
    mid = len(word) // 2
    left, right = word[:mid], word[mid:]
    kind = 0 if left == right else 1 if left == mirror(right) else 2
    return (kind, *sorted((profile(left), profile(right))))


def enumerate_populations(leaves):
    sizes, achiral = Counter(), Counter()
    for word in product((0, 1), repeat=leaves):
        p = profile(word)
        sizes[p] += 1
        if word == mirror(word):
            achiral[p] += 1
    return Counter((n, achiral[p]) for p, n in sizes.items())


def census(max_height=6):
    groups = Counter({(2, 0): 1})
    previous = Fraction(1)
    for h in range(max_height + 1):
        m = 2**h
        if h <= 4:
            assert enumerate_populations(m) == groups
        total = sum(n * size for (n, _), size in groups.items())
        fixed = sum(a * size for (_, a), size in groups.items())
        assert total == 2**m and fixed == (0 if h == 0 else 2 ** (m // 2))
        ties = sum(n * n * size for (n, _), size in groups.items())
        p = Fraction(ties, total**2)
        largest = max(n for n, _ in groups)
        assert p <= 2 * previous**2
        if h >= 2:
            assert largest >= 2 ** (1 + m // 2)
            assert p <= Fraction(1, 2) * Fraction(5, 8) ** (m // 4)
        print(h, m, groups.total(), largest, ties, f"{float(p):.10g}", sep="\t")
        if h < max_height:
            groups = advance(groups)
        previous = p


def projection_census():
    # Include only the certified bottom two levels. Upper pairs are unordered.
    groups = Counter(n for n, _ in enumerate_populations(4).elements())
    assert groups == {2: 4, 8: 1}
    print("height\tprojected_profiles\tordered_collisions\tprobability_upper_bound")
    for h in range(2, 7):
        total = sum(n * k for n, k in groups.items())
        collisions = sum(n**2 * k for n, k in groups.items())
        probability = Fraction(collisions, total**2)
        assert probability <= Fraction(1, 2) * Fraction(5, 8) ** (2 ** (h - 2))
        print(h, groups.total(), collisions, f"{float(probability):.12g}", sep="\t")
        next_groups = Counter()
        for n, copies in groups.items():
            next_groups[n * n] += copies
            if copies > 1:
                next_groups[2 * n * n] += comb(copies, 2)
            for m, other_copies in groups.items():
                if m < n:
                    next_groups[2 * n * m] += copies * other_copies
        groups = next_groups


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print("height\tleaves\tprofiles\tlargest\tordered_collisions\tprobability")
    census()
    projection_census()
