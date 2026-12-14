"""Test four-point relations on all maps to two bits in four variables.

Adding affine functions to either output and changing the output basis
preserves the set of vanishing flats. Use each output space modulo
affine functions once, including spaces of dimensions zero and one,
and check the exceptional assignment on every affine plane.
"""

import json
from collections import Counter
from itertools import combinations, product
from math import comb


def planes(points):
    for a, b, c in combinations(points, 3):
        d = a ^ b ^ c
        if c < d:
            yield a, b, c, d


def nonbasis(points):
    return [p for p in points if p.bit_count() >= 2]


def normalized(support, free):
    # Remove the affine function agreeing at zero and at each unit vector.
    mask = sum(x for x in support if x.bit_count() == 1)
    at_zero = int(0 in support)
    return sum(
        1 << j
        for j, p in enumerate(free)
        if ((p in support) + (mask & p).bit_count() + at_zero * (1 + p.bit_count())) % 2
    )


def evaluations(m):
    points = range(1 << m)
    free = nonbasis(points)
    rows = [
        sum(1 << i for i, p in enumerate(free) if p in plane)
        for plane in planes(points)
    ]
    assert len(rows) == comb(1 << m, 3) // 4
    assert all(rows)
    columns = [
        sum(1 << i for i, row in enumerate(rows) if (row & f).bit_count() % 2)
        for f in range(1 << len(free))
    ]
    assert len(set(columns)) == len(columns)
    return rows, columns


def rank(selection, rows, limit):
    """Rank of selected plane indicators restricted to the free positions."""
    pivots = {}
    while selection:
        bit = selection & -selection
        selection ^= bit
        row = rows[bit.bit_length() - 1]
        while row:
            k = row.bit_length()
            if k not in pivots:
                pivots[k] = row
                if len(pivots) == limit:
                    return limit
                break
            row ^= pivots[k]
    return len(pivots)


def exceptional_forms():
    points = range(16)
    free = nonbasis(points)
    expected = set()
    for plane in planes(points):
        for a, b in combinations(plane, 2):
            # Values A, B, A+B, A+B respectively at a, b and the rest.
            x = normalized(set(plane) - {b}, free)
            y = normalized(set(plane) - {a}, free)
            assert x and y and x != y
            expected.add(tuple(sorted((x, y, x ^ y))))
    assert len(expected) == 140 * 6
    return expected


def four_inputs():
    rows, columns = evaluations(4)
    all_planes = (1 << len(rows)) - 1
    expected = exceptional_forms()
    counts = Counter()
    exceptions = set()
    assert rank(all_planes, rows, 11) == 11
    for column in columns[1:]:
        assert rank(all_planes ^ column, rows, 10) == 10
    for x, y in combinations(range(1, len(columns)), 2):
        if (x ^ y) <= y:
            continue
        selected = all_planes ^ (columns[x] | columns[y])
        # Both outputs vanish on every selected row, so 11 - 2 = 9 bounds the rank.
        value = rank(selected, rows, 9)
        counts[value] += 1
        if value < 9:
            exceptions.add((x, y, x ^ y))
    assert sum(counts.values()) == comb(2047, 2) // 3
    assert exceptions == expected
    assert set(counts) == {8, 9}
    return {
        "planes": len(rows),
        "output_spaces_by_dimension": [1, len(columns) - 1, sum(counts.values())],
        "binary_ranks": {**dict(sorted(counts.items())), 10: len(columns) - 1, 11: 1},
    }


def d_size(columns, x, y, z):
    """Distinct plane sums, including zero from repeated input points."""
    a, b, c = columns[x], columns[y], columns[z]
    values = {0}
    for j in range((a | b | c).bit_length()):
        values.add(((a >> j) & 1) | (((b >> j) & 1) << 1) | (((c >> j) & 1) << 2))
    return len(values)


def three_inputs():
    rows, columns = evaluations(3)
    count = 0
    for x, y, z in product(range(16), repeat=3):
        if 0 in (x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z):
            continue
        assert d_size(columns, x, y, z) == 8
        count += 1
    assert count == 15 * 14 * 12
    return {"planes": len(rows), "ordered_independent_triples": count, "range_size": 8}


def witness():
    points = range(16)
    free = nonbasis(points)
    rows, columns = evaluations(4)
    x, y, z = (normalized(s, free) for s in ({0}, {1}, {2, 3}))
    assert d_size(columns, x, y, z) == 7
    assert columns[x] & columns[y] & columns[z] == 0
    return {"planes": len(rows), "range_size": 7, "missing": "111"}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(
        json.dumps(
            {
                "three_inputs": three_inputs(),
                "four_inputs": four_inputs(),
                "witness": witness(),
            },
            indent=2,
        )
    )
