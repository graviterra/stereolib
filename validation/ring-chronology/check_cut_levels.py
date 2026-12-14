"""Classify full levels on four sites with eight distinct arm magnitudes.

All calculations use integers. The normalization fixes one row to all
positive signs. Other rows are specified by their negative indicators.
The second half of the replay exhausts the pairings, the possible
partitions of each parity class, and the two-site replacement.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd


def project(row, pivot, index):
    return tuple(
        pivot[index] * x - row[index] * y for x, y in zip(row, pivot, strict=True)
    )


def reduce_vetoes(vetoes, pivot, index):
    """A vetoed vector in the row span would annihilate the weights."""
    result = set()
    for row in vetoes:
        residual = project(row, pivot, index)
        divisor = gcd(*residual)
        if not divisor:
            return None
        if next(x for x in residual if x) < 0:
            divisor = -divisor
        result.add(tuple(x // divisor for x in residual))
    return result


def level_from_pivots(pivots, width):
    """Recover the primitive normal and the absolute nonzero level."""
    free = set(range(width)) - {j for j, _ in pivots}
    assert len(free) == 1
    normal = [int(i in free) for i in range(width)]
    for j, row in reversed(pivots):
        other = sum(x * y for x, y in zip(normal, row, strict=True))
        normal = [v * row[j] for v in normal]
        normal[j] = -other
        divisor = gcd(*normal)
        normal = [v // divisor for v in normal]
    for _, row in pivots:
        assert sum(x * y for x, y in zip(normal, row, strict=True)) == 0
    return tuple(sorted(map(abs, normal))), abs(sum(normal))


def classify(width):
    """Enumerate row sets modulo arm switches and permutations."""
    eye = [tuple(int(i == j) for i in range(width)) for j in range(width)]
    vetoes = (
        eye
        + [(1,) * width]
        + [
            tuple(x + sign * y for x, y in zip(first, second, strict=True))
            for first, second in combinations(eye, 2)
            for sign in (1, -1)
        ]
    )
    sizes = Counter()
    levels = Counter()
    distances = range(4, width, 2)
    candidates = [row for row in product((0, 1), repeat=width) if sum(row) in distances]

    def extend(columns, rows, pivots, vetoes):
        size = 1 + len(rows)
        sizes[size] += 1
        if size == width:
            levels[level_from_pivots(pivots, width)] += 1
            return
        for row in candidates:
            if rows and row <= rows[-1]:
                continue
            # Within each previous tie, keep columns lexicographically sorted.
            if any(
                columns[i] == columns[i + 1] and row[i] > row[i + 1]
                for i in range(width - 1)
            ):
                continue
            if any(
                sum(x ^ y for x, y in zip(row, other, strict=True)) not in distances
                for other in rows
            ):
                continue
            residual = row
            for index, pivot in pivots:
                residual = project(residual, pivot, index)
            # At most eight arms. The sign rows in a common open half-space
            # have nonpositive pair products and are linearly independent.
            assert any(residual)
            index = next(i for i, value in enumerate(residual) if value)
            remaining = reduce_vetoes(vetoes, residual, index)
            if remaining is not None:
                extend(
                    [2 * c + x for c, x in zip(columns, row, strict=True)],
                    rows + [row],
                    pivots + [(index, residual)],
                    remaining,
                )

    extend([0] * width, [], [], vetoes)
    return sizes, levels


def pairings(weights):
    if not weights:
        yield ()
        return
    for j in range(1, len(weights)):
        for rest in pairings(weights[1:j] + weights[j + 1 :]):
            yield ((weights[0], weights[j]),) + rest


def spectrum(pairs):
    """Fix the first arm positive. Count orientations at each absolute level."""
    result = defaultdict(Counter)
    for tail in product((-1, 1), repeat=2 * len(pairs) - 1):
        signs = (1, *tail)
        word = value = 0
        for j, (a, b) in enumerate(pairs):
            s, t = signs[2 * j : 2 * j + 2]
            word |= (s != t) << j
            value += a * s + b * t
        result[abs(value)][word] += 1
    return result


def parity_words(n, parity):
    return {i for i in range(1 << n) if i.bit_count() % 2 == parity}


def covers(available, missing):
    if not missing:
        yield ()
        return
    word = min(missing)
    for level, readings in available.items():
        if word in readings and readings <= missing:
            for tail in covers(available, missing - readings):
                yield tuple(sorted((level, *tail)))


def verify():
    result = {}
    for width, maximum in ((4, 1), (6, 3), (8, 8)):
        sizes, levels = classify(width)
        assert max(sizes) == maximum
        result[f"ordered_matrices_{width}_arms"] = dict(sorted(sizes.items()))
    assert levels == {
        ((1, 3, 5, 7, 9, 11, 13, 15), 8): 498,
        ((1, 3, 5, 7, 9, 11, 15, 17), 4): 567,
    }
    permitted = []
    for weights, level in sorted(levels):
        checked = 0
        for pairing in pairings(weights):
            checked += 1
            rows = spectrum(pairing)[level]
            if sum(rows.values()) == 8 and any(
                set(rows) == parity_words(4, p) for p in (0, 1)
            ):
                permitted.append((pairing, level))
        assert checked == 105
    assert permitted == [(((1, 17), (3, 11), (5, 7), (9, 15)), 4)]
    pairs, _ = permitted[0]
    table = spectrum(pairs)
    available = {
        level: set(words)
        for level, words in table.items()
        if level and max(words.values()) == 1
    }
    options = [sorted(covers(available, parity_words(4, p))) for p in (0, 1)]
    assert options == [[(4,), (28, 48, 68)], [(30, 38)]]
    small = spectrum(((21, -5), (17, -5)))
    assert small.keys() <= table.keys() and 0 not in small
    for parity, choices in enumerate(options):
        for choice in choices:
            for word in range(4):
                assert sum(
                    small[level][word] for level in choice if level in small
                ) == int(word.bit_count() % 2 == parity)
    result.update(
        paired_full_level=permitted,
        levels={k: dict(sorted(rows.items())) for k, rows in sorted(table.items())},
        even_partitions=options[0],
        odd_partitions=options[1],
        replacement={
            k: dict(sorted(rows.items())) for k, rows in sorted(small.items())
        },
    )
    return result


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with Python assertions enabled.")
    print(json.dumps(verify(), indent=2))
