"""Rule out a ten-row minimum on an affine half with three hidden bits.

Orient the first common active slot and separate the labels by the second.
Each other slot specifies a binary value on the complement of an affine
flat. A row is a subcube fixing the slots in which its label participates.
Only two group sizes need testing, since the smaller size must be odd.
All sets of labels are bit masks. No input or external packages required.
"""

import json
from collections.abc import Iterator
from functools import cache, reduce
from itertools import combinations, permutations, product
from operator import xor

LABELS = range(8)
ALL = 255
PAIRS = {sum(1 << i for i in s) for s in combinations(LABELS, 2)}
PLANES = {sum(1 << i for i in s) for s in combinations(LABELS, 4) if not reduce(xor, s)}
INACTIVE = {0, *(1 << i for i in LABELS), *PAIRS, *PLANES}
SUPPORTS = sorted(ALL ^ s for s in INACTIVE)
Column = tuple[int, tuple[int, ...]]
Depths = tuple[int, ...]


@cache
def profiles(n: int) -> set[Depths]:
    """Every partition of unity into n powers of 1/2, as a sorted tuple."""
    if n == 1:
        return {(0,)}
    return {
        tuple(sorted(i + 1 for i in a + b))
        for k in range(1, n)
        for a in profiles(k)
        for b in profiles(n - k)
    }


def depths(n: int) -> Iterator[Depths]:
    for p in profiles(n):
        yield from sorted(set(permutations(p)))


def choices(small: int, depth: Depths) -> list[Column]:
    """On each half a slot fixed by some labels must be balanced by volume."""
    value = tuple(64 >> d for d in depth)

    @cache
    def volume(x: int) -> int:
        return sum(value[i] for i in LABELS if x >> i & 1)

    @cache
    def balanced(x: int) -> list[int]:
        return [s for s in range(x + 1) if s & x == s and 2 * volume(s) == volume(x)]

    result = []
    for a in SUPPORTS:
        if any(d == 0 and a >> i & 1 for i, d in enumerate(depth)):
            continue
        halves = balanced(a & small), balanced(a & (ALL ^ small))
        # Complementing this coordinate is immaterial. Keep its highest
        # participating label positive (encoded as bit zero).
        signs = tuple(x | y for x, y in product(*halves) if 2 * (x | y) < a)
        if signs:
            result.append((a, signs))
    return result


def columns(
    remaining: Depths, allowed: list[Column], start: int = 0
) -> Iterator[tuple[Column, ...]]:
    if not any(remaining):
        yield ()
        return
    # Each remaining slot consumes at least four label incidences.
    if 4 * max(remaining) > sum(remaining):
        return
    for pos in range(start, len(allowed)):
        a, _ = allowed[pos]
        new = tuple(d - ((a >> i) & 1) for i, d in enumerate(remaining))
        if min(new) >= 0:
            for tail in columns(new, allowed, pos):
                yield (allowed[pos], *tail)


def census(n: int) -> dict[str, int]:
    small = (1 << n) - 1
    pairs = {p for p in PAIRS if (p & small).bit_count() % 2 == 0}
    planes = {p for p in PLANES if (p & small).bit_count() % 2 == 0}
    profiles_tried = multisets = disjoint = 0
    for left, right in product(depths(n), depths(8 - n)):
        depth = left + right
        profiles_tried += 1
        for cols in columns(depth, choices(small, depth)):
            multisets += 1
            for signs in product(*(values for _, values in cols)):
                # A test requires some slot active throughout with odd sign xor.
                hit = {
                    p
                    for p in pairs | planes
                    if any(
                        a & p == p and (s & p).bit_count() % 2
                        for (a, _), s in zip(cols, signs, strict=True)
                    )
                }
                if not pairs <= hit:
                    continue
                disjoint += 1
                if planes <= hit:
                    raise AssertionError((n, depth, cols, signs))
    return {
        "labeled_depths": profiles_tried,
        "support_multisets": multisets,
        "disjoint_assignments": disjoint,
        "surviving_plane_test": 0,
    }


if __name__ == "__main__":
    print(json.dumps({"1+7": census(1), "3+5": census(3)}, indent=2))
