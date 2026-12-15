"""Check all possible balanced sign tables at width eight and size a power of two >= 16.

Group the sorted positive weights of a generic defining equation by equality.
Each entry of a profile counts negatives in one group. The necessary tests
deliberately allow profiles that need not coexist for any actual weights.
Also test two four-group planes on eight ports with an internal sign pair.
"""

import json
from collections import Counter
from collections.abc import Iterator
from fractions import Fraction
from itertools import (
    accumulate,
    combinations_with_replacement,
    pairwise,
    product,
)
from math import comb, lcm, prod

Vector = tuple[int, ...]
WIDTH = 8


def compositions(n: int) -> Iterator[Vector]:
    if n == 0:
        yield ()
    for i in range(1, n + 1):
        for tail in compositions(n - i):
            yield (i, *tail)


def complement(groups: Vector, profile: Vector) -> Vector:
    return tuple(m - x for m, x in zip(groups, profile, strict=True))


def candidates(groups: Vector, size: int) -> Iterator[tuple[Vector, ...]]:
    """Enumerate profile lists including both orientations, up to row order."""

    def possible(coeff: Vector) -> bool:
        # The coefficients pair with the strictly positive gaps of the weights.
        return not any(coeff) or min(coeff) < 0 < max(coeff)

    def extend(
        start: int, left: int, chosen: tuple[Vector, ...], tests: tuple[Vector, ...]
    ) -> Iterator[tuple[Vector, ...]]:
        if left == 0:
            yield chosen
            return
        for i in range(start, len(options)):
            profiles, cost, row = options[i]
            if cost > left:
                continue
            if chosen and (sum(chosen[0]) - sum(profiles[0])) % 2:
                continue
            if not all(
                possible(tuple(x + sign * y for x, y in zip(row, prev, strict=True)))
                for prev in tests
                for sign in (-1, 1)
            ):
                continue
            yield from extend(i + 1, left - cost, chosen + profiles, (*tests, row))

    options = []
    for profile in product(*(range(m + 1) for m in groups)):
        other = complement(groups, profile)
        if profile < other:
            continue
        coeff = tuple(2 * x - m for m, x in zip(groups, profile, strict=True))
        row = tuple(accumulate(reversed(coeff)))
        if not possible(row):
            continue
        profiles = (profile,) if profile == other else (profile, other)
        cost = len(profiles) * prod(
            comb(m, x) for m, x in zip(groups, profile, strict=True)
        )
        if cost <= size:
            options.append((profiles, cost, row))
    yield from extend(0, size, (), ())


def expand(groups: Vector, profiles: tuple[Vector, ...]) -> list[Vector]:
    bounds = tuple(accumulate((0, *groups)))
    return [
        row
        for row in product((-1, 1), repeat=WIDTH)
        if tuple(row[i:j].count(-1) for i, j in pairwise(bounds)) in profiles
    ]


def basis(rows: list[Vector]) -> list[list[Fraction]]:
    """A rational row basis whose pivot columns restrict to the identity."""
    pivots: dict[int, list[Fraction]] = {}
    for vector in rows:
        r = list(map(Fraction, vector))
        for i, b in pivots.items():
            if r[i]:
                r = [x - r[i] * y for x, y in zip(r, b, strict=True)]
        if not any(r):
            continue
        j = next(i for i, x in enumerate(r) if x)
        r = [x / r[j] for x in r]
        for i, b in pivots.items():
            if b[j]:
                pivots[i] = [x - b[j] * y for x, y in zip(b, r, strict=True)]
        pivots[j] = r
    return list(pivots.values())


def removable(rows: list[Vector], rank: int, j: int) -> bool:
    reduced = basis([r[:j] + r[j + 1 :] for r in rows])
    if len(reduced) != rank:
        return False
    # Injectivity gives at least len(rows) projected signs. Count them all.
    columns = tuple(zip(*reduced, strict=True))
    count = sum(
        all(
            abs(sum(x * y for x, y in zip(signs, c, strict=True))) == 1 for c in columns
        )
        for signs in product((-1, 1), repeat=rank)
    )
    return count == len(rows)


def extra_signs(rows: list[Vector]) -> bool:
    """Enumerate combinations in the basis, clearing denominators per column."""
    columns = []
    reduced = basis(rows)
    for col in zip(*reduced, strict=True):
        if sum(bool(x) for x in col) == 1 and sum(map(abs, col)) == 1:
            continue
        scale = lcm(*(x.denominator for x in col))
        columns.append((scale, tuple(int(x * scale) for x in col)))
    seen = 0
    for signs in product((-1, 1), repeat=len(reduced) - 1):
        if all(
            abs(w[-1] + sum(x * y for x, y in zip(signs, w[:-1], strict=True))) == scale
            for scale, w in columns
        ):
            seen += 1
            if seen > len(rows):
                return True
    return False


def two_planes() -> dict[str, int]:
    """Pin the internal pair to ++ or +-. Each pinned list has four rows."""
    plus = [
        (1, 1) + tuple(-1 if i // 2 == j else 1 for i in range(8)) for j in range(4)
    ]
    counts = Counter()
    for pairs in combinations_with_replacement(
        tuple(combinations_with_replacement(range(8), 2)), 4
    ):
        labels = tuple(label for pair in pairs for label in pair)
        sizes = tuple(sum(label // 2 == j for label in labels) for j in range(4))
        if min(sizes) == 0 or len({s % 2 for s in sizes}) != 1:
            continue
        if (sum(labels) + sizes[0]) % 2 != 1:
            continue
        minus = [
            (1, -1)
            + tuple((-1) ** ((label % 2) ^ (label // 2 == j)) for label in labels)
            for j in range(4)
        ]
        if not extra_signs(plus + minus):
            raise AssertionError((pairs, sizes))
        counts["".join(map(str, sorted(sizes)))] += 1
    if counts != {"2222": 1216, "1133": 3648, "1115": 960}:
        raise AssertionError(counts)
    return dict(counts)


def replay() -> dict:
    results = {}
    for size in (16, 32, 64, 128):
        counts = Counter()
        for groups in compositions(WIDTH):
            for profiles in candidates(groups, size):
                rows = expand(groups, profiles)
                if len(rows) != size or len({prod(row) for row in rows}) != 1:
                    raise AssertionError((groups, profiles))
                rank = len(basis(rows))
                count = sum(removable(rows, rank, i) for i in range(WIDTH))
                if count == 0:
                    raise AssertionError((groups, profiles, rank))
                counts[count] += 1
        results[size] = dict(counts)
    expected = {16: {1: 8, 2: 9, 4: 12, 8: 1}, 32: {}, 64: {}, 128: {}}
    if results != expected:
        raise AssertionError(results)
    return results


if __name__ == "__main__":
    print(
        json.dumps(
            {"width_eight": replay(), "two_planes": two_planes()},
            indent=2,
            sort_keys=True,
        )
    )
