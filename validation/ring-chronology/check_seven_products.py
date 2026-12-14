"""Replay the two-list obstruction for twelve crossing sites and sixteen signs.

Columns are six-bit integers, least significant bit first. Two more bits
(the parity and zero) complete the eight rows. All search, linear algebra,
and class counts use integers. The accompanying proof establishes why these
normalized lists suffice and why the profiles exclude a complement.
"""

import json
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import gcd, lcm

ROWS = (0, 1, 2, 4, 8, 16, 32, 63)
BASIS = (7, 25, 42)
LABEL_PATTERNS = (
    ((0, 1, 2, 4), (6, 2, 2, 2)),
    ((0, 1, 2, 4), (4, 4, 2, 2)),
    ((0, 1, 2, 3, 4), (4, 2, 2, 2, 2)),
    ((4, 0, 1, 2, 3), (4, 2, 2, 2, 2)),
    ((0, 1, 2, 3, 4, 5), (2, 2, 2, 2, 2, 2)),
)
SHAPES = ((2, 2, 2, 2, 2, 2), (2, 2, 2, 2, 4), (2, 2, 4, 4), (2, 2, 2, 6))
ALL_PATTERNS = (1 << 64) - 1
NEIGHBORS = tuple(sum(1 << (c ^ d) for d in ROWS) for c in range(64))


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def affine_rank(columns):
    pivots = []
    for column in columns:
        row = column ^ columns[0]
        for pivot in pivots:
            row = min(row, row ^ pivot)
        if row:
            pivots.append(row)
    return len(pivots)


def span(first, second, third):
    return frozenset(
        (
            0,
            first,
            second,
            third,
            first ^ second,
            first ^ third,
            second ^ third,
            first ^ second ^ third,
        )
    )


def directions():
    """All maximal totally singular three-spaces of the quadratic form."""
    singular = {x for x in range(64) if x.bit_count() in (0, 3, 4)}
    require(
        {x ^ y for x, y in combinations(ROWS, 2)} == set(range(64)) - singular,
        "unexpected difference set",
    )
    spaces = set()
    for triple in combinations(singular - {0}, 3):
        space = span(*triple)
        if len(space) == 8 and space <= singular:
            spaces.add(space)
    require(len(spaces) == 30 and span(*BASIS) in spaces, "direction count")
    return sorted(spaces, key=sorted)


def check_label_patterns():
    """Independently cover all positive even multiplicities by affine permutations."""
    expected = set()
    for labels in combinations_with_replacement(range(8), 6):
        if affine_rank(labels) == 3:
            expected.add(tuple(2 * labels.count(i) for i in range(8)))
    covered = set()
    for basis in product(range(1, 8), repeat=3):
        if len(span(*basis)) != 8:
            continue
        linear = [
            sum(((j & b).bit_count() % 2) << i for i, b in enumerate(basis))
            for j in range(8)
        ]
        for shift in range(8):
            for tags, sizes in LABEL_PATTERNS:
                counts = [0] * 8
                for tag, size in zip(tags, sizes, strict=True):
                    counts[linear[tag] ^ shift] = size
                covered.add(tuple(counts))
    require(covered == expected, "affine normalization missed a label distribution")
    return len(covered)


def character(column, basis):
    return sum(((column & row).bit_count() % 2) << i for i, row in enumerate(basis))


@cache
def partial_lists(label, size):
    """A block of equal character, its covering mask and its binary sum."""
    pool = [c for c in range(64) if character(c, BASIS) == label]
    result = []
    for columns in combinations_with_replacement(pool, size):
        mask = total = 0
        for c in columns:
            mask |= NEIGHBORS[c]
            total ^= c
        result.append((mask, total, columns))
    return result


def normalized_lists(labels, sizes):
    """Enumerate all normalized lists passing the sum, covering and rank tests."""
    blocks = [partial_lists(t, n) for t, n in zip(labels, sizes, strict=True)]
    # Translations in the kernel of the labeling preserve every label.
    least = blocks[0][0][2][0]
    blocks[0] = [row for row in blocks[0] if row[2][0] == least]
    last = defaultdict(list)
    for mask, total, columns in blocks[-1]:
        last[total].append((mask, columns))
    # At most eight new points can be covered by each remaining column.
    thresholds = [64 - 8 * sum(sizes[i + 1 :]) for i in range(len(blocks))]

    def visit(i, covered, total, prefix):
        if i == len(blocks) - 1:
            for mask, columns in last.get(total, ()):
                if (covered | mask) == ALL_PATTERNS:
                    result = prefix + columns
                    if affine_rank(result) == 6:
                        yield result
            return
        for mask, value, columns in blocks[i]:
            union = covered | mask
            if union.bit_count() >= thresholds[i]:
                yield from visit(i + 1, union, total ^ value, prefix + columns)

    yield from visit(0, 0, 0, ())


def sign_count(columns):
    """Return zero for rank below eight, else the exact sign count in the row span."""
    rows = [[1 - 2 * ((c & d).bit_count() % 2) for c in columns] for d in ROWS]
    pivots = []
    for col in range(len(columns)):
        i = len(pivots)
        if i == len(rows):
            break
        p = next((j for j in range(i, len(rows)) if rows[j][col]), None)
        if p is None:
            continue
        pivots.append(col)
        rows[i], rows[p] = rows[p], rows[i]
        pivot = rows[i]
        for j, row in enumerate(rows):
            if j == i or not row[col]:
                continue
            values = [
                x * pivot[col] - y * row[col] for x, y in zip(row, pivot, strict=True)
            ]
            divisor = gcd(*values) or 1
            rows[j] = [x // divisor for x in values]
    if len(pivots) != len(rows):
        return 0
    denominator = lcm(*(row[p] for row, p in zip(rows, pivots, strict=True)))
    numerators = [
        [x * (denominator // row[p]) for x in row]
        for row, p in zip(rows, pivots, strict=True)
    ]
    tests = [
        column
        for j, column in enumerate(zip(*numerators, strict=True))
        if j not in pivots
    ]
    return sum(
        all(
            abs(sum(x * y for x, y in zip(signs, column, strict=True))) == denominator
            for column in tests
        )
        for signs in product((1, -1), repeat=8)
    )


def has_odd_component(edges):
    """Join equal-weight pairs. Test the parity of all component orders."""
    components = [1 << i for i in range(12)]
    for a, b in edges:
        merged = components[a] | components[b]
        for i in range(12):
            if merged & (1 << i):
                components[i] = merged
    return any(mask.bit_count() % 2 for mask in components)


def direction_profile(columns, spaces):
    counts = [0] * len(SHAPES)
    retained = []
    for space in spaces:
        groups = defaultdict(list)
        for i, column in enumerate(columns):
            groups[character(column, sorted(space))].append(i)
        shape = tuple(sorted(map(len, groups.values())))
        if any(size % 2 for size in shape):
            continue
        counts[SHAPES.index(shape)] += 1
        pairs = [group for group in groups.values() if len(group) == 2]
        retained.append((space, pairs))
    subfamilies = 0
    for size in range(1, len(retained) + 1):
        for family in combinations(retained, size):
            if frozenset.intersection(*(space for space, _ in family)) != {0}:
                continue
            if has_odd_component(pair for _, pairs in family for pair in pairs):
                subfamilies += 1
    return tuple(counts), subfamilies


def verify():
    spaces = directions()
    distributions = check_label_patterns()
    profiles = Counter()
    counts = []
    for labels, sizes in LABEL_PATTERNS:
        candidates = 0
        for columns in normalized_lists(labels, sizes):
            candidates += 1
            if sign_count(columns) == 16:
                profiles[direction_profile(columns, spaces)] += 1
        counts.append(candidates)
    require(counts == [108, 96, 264, 96, 512], "unexpected column list counts")
    require(
        profiles
        == {((2, 4, 2, 0), 20): 320, ((2, 0, 2, 4), 0): 184, ((1, 1, 1, 1), 0): 172},
        "unexpected direction profiles",
    )
    # Each class contributes at most 2, 6 or 20 signs at sizes 2, 4 or 6.
    # A nonpairable four-class has at most two. If all weights are
    # pairable, at most one direction permits pairing in every class.
    pairable = max(2**6, 2**4 * 6, 2**2 * 6**2, 2**3 * 20)
    pairable += max(profile[2] for profile, _ in profiles) * (2**2 * 2**2)
    nonpairable = max(
        profile[1] * (2**4 * 2) + profile[2] * (2**2 * 2 * 6)
        for profile, n in profiles
        if n
    )
    required = 2**12 // 16
    require(max(pairable, nonpairable) < required, "capacity check failed")
    return {
        "singular_directions": len(spaces),
        "label_distributions": distributions,
        "normalized_counts": counts,
        "total_candidates": sum(counts),
        "rank_eight_lists_with_sixteen_signs": sum(profiles.values()),
        "class_shapes": SHAPES,
        "profiles": [
            {"counts_by_shape": profile, "subfamilies_per_list": n, "lists": total}
            for (profile, n), total in profiles.most_common()
        ],
        "complement_size_bounds": {
            "pairable": pairable,
            "nonpairable": nonpairable,
            "required": required,
        },
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2, sort_keys=True))
