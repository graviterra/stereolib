"""Enumerate binary affine relations and replay the constructed real equations."""

import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_affine_lift import analyze


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def subspaces(n):
    """Grow spans as explicit sets; keep one basis of check masks per span."""
    spans = {frozenset({0}): ()}
    while spans:
        new = {}
        for space, basis in spans.items():
            yield space, basis
            for x in range(1, 1 << n):
                if x not in space:
                    extension = space | {y ^ x for y in space}
                    new.setdefault(extension, (*basis, x))
        spans = new


def words(n, checks):
    return [
        x
        for x in range(1 << n)
        if all((x & mask).bit_count() % 2 == rhs for mask, rhs in checks)
    ]


def all_linear_checks(n):
    """Every reduced row echelon matrix once, including the empty matrix."""
    for rank in range(n + 1):
        for pivots in combinations(range(n), rank):
            free = [i for i in range(n) if i not in pivots]
            options = []
            for pivot in pivots:
                rows = [1 << pivot]
                for i in free:
                    if i > pivot:
                        rows += [row | (1 << i) for row in rows]
                options.append(rows)
            yield from product(*options)


def census(n):
    """One representative per direction, with all affine translates weighted."""
    counts = Counter()
    spaces = 0
    for masks in all_linear_checks(n):
        checks = [(mask, 0) for mask in masks]
        result = analyze(n, checks)
        require(result.minimum is not None, result)
        cost = result.minimum
        if not result.unique_witnesses:
            other = analyze(n, checks, require_unique=True)
            require(n == 8 and cost == 3 and other.minimum == 4, result)
            key = "3_with_ambiguity"
        else:
            key = str(cost)
        counts[key] += 1 << len(masks)
        spaces += 1
    require(counts["3_with_ambiguity"] == (1120 if n == 8 else 0), counts)
    return {
        "linear_spaces": spaces,
        "affine_relations": sum(counts.values()),
        "costs": counts,
    }


def oracle(n, legal):
    """Find all small check bases from raw coordinate strings, including a constant."""
    universe = (1 << len(legal)) - 1
    reps = {0}
    for j in range(n):
        col = sum(((x >> j) & 1) << i for i, x in enumerate(legal))
        reps.add(min(col, universe ^ col))
    rank = len(legal).bit_length()
    codim = len(reps) - rank
    if not codim:
        return 0
    fours = 0
    for a, b, c, d in combinations(reps, 4):
        if a ^ b ^ c ^ d in (0, universe):
            fours += 1
    if codim == 1:
        return 1 if fours else 2
    if codim == 2:
        return 2 if fours >= 2 else 3
    # At most seven distinct positions. Three independent checks require
    # dimension four, so the labels are seven points of the affine 3-cube.
    require(codim == 3 and fours == 7, (codim, fours))
    return 3


def verify(n, checks, small=False, unique=False):
    result = analyze(n, checks, require_unique=unique)
    legal = words(n, checks)
    if small:
        expected = oracle(n, legal)
        require(result.minimum == expected, (checks, result, expected))
    require(
        (result.minimum is not None) == (result.lower_bound == result.upper_bound),
        result,
    )
    require(result.lower_bound <= result.upper_bound, result)
    # Enumerate all hidden signs and count all witnesses, including for rejections.
    counts = [0] * (1 << n)
    for pattern in range(1 << (n + result.upper_bound)):
        if all(
            sum(-v if (pattern << 1) >> i & 1 else v for i, v in enumerate(row)) == 0
            for row in result.equations
        ):
            counts[pattern % len(counts)] += 1
    require([x for x, c in enumerate(counts) if c] == legal, (checks, result, counts))
    require(result.unique_witnesses == (max(counts) == 1), result)
    require(not unique or result.unique_witnesses, result)
    if not result.unique_witnesses:
        require(max(counts) == 2, result)
    return result


def main():
    totals = {}
    for n in range(7):
        dist = Counter()
        for _, basis in subspaces(n):
            for rhs in range(1 << len(basis)):
                checks = [(a, (rhs >> i) & 1) for i, a in enumerate(basis)]
                result = verify(n, checks, True)
                dist[result.lower_bound] += 1
        totals[n] = dict(dist)
    require(sum(totals[6].values()) == 26387, totals)
    walsh = verify(8, [(15, 0), (51, 0), (85, 0), (240, 0)])
    require(walsh.minimum == 4, walsh)
    for overlap in range(3):
        result = verify(8 - overlap, [(15, 1), (15 << (4 - overlap), 0)])
        require(result.minimum == 2, overlap)
    for n in range(3, 11):
        for value in range(2):
            result = verify(n, [((1 << n) - 1, value)])
            require(result.minimum == ((n - 1) // 2).bit_length(), n)
    for a, b, c in [(2, 2, 8), (2, 4, 4), (1, 5, 5), (3, 3, 5), (1, 3, 9)]:
        checks = [((1 << (a + b)) - 1, 0), (((1 << (a + c)) - 1) << b, 1)]
        result = verify(a + b + c, checks)
        require(result.minimum == 4, result)
    for constant in (0, 1):
        for x in range(2):
            for y in range(2):
                # Optionally pin one of the common triple's positions.
                checks = [(63 >> constant, x), (455 >> constant, y)]
                for unique in (False, True):
                    result = verify(9 - constant, checks, unique=unique)
                    require(result.minimum == 3 + unique, result)
                    require(result.unique_witnesses == unique, result)
    # A nonminimal input basis of three checks on twelve essential positions.
    for checks in ([(255, 0), (4080, 1), (4095, 0)], [(15, 0), (240, 1), (3840, 0)]):
        result = verify(12, checks)
        require(result.minimum == 3, result)
    for cols in (
        (1, 2, 3, 4, 5, 6, 7, 7, 7),
        (1, 1, 2, 2, 4, 4, 7, 7, 7, 7),
        (1, 1, 2, 2, 3, 3, 4, 4, 5, 5),
    ):
        checks = [
            (sum(1 << i for i, v in enumerate(cols) if v & bit), 0) for bit in (1, 2, 4)
        ]
        result = verify(len(cols), checks)
        require(result.lower_bound == 4, result)
    result = analyze(18, [(511, 0), (511 << 9, 1)])
    require(
        (result.minimum, result.lower_bound, result.upper_bound) == (None, 4, 6), result
    )
    for bad in [[(1, 0), (1, 1)], [(0, 1)], [(4, 1)], [(1, -1)], [(-1, 0)]]:
        try:
            analyze(2, bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print(
        json.dumps(
            {
                "lower_bound_counts": totals,
                "affine_relations": sum(sum(c.values()) for c in totals.values()),
                "by_translation": {n: census(n) for n in (7, 8)},
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
