"""Check first-nonzero-bit graphs and their formal binary lifts.

Inputs occupy the low d+1 bits, with the last two bits selecting a slice.
Only the zero slice has nonzero output. These finite checks do not assume
that any graph is the solution set of real sign equations.
"""

import json
from collections import Counter
from collections.abc import Iterable
from functools import cache
from itertools import combinations


def rank(values: Iterable[int]) -> int:
    """Compute rank over the binary field by highest-bit elimination."""
    basis = {}
    for v in values:
        while v and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        if v:
            basis[v.bit_length()] = v
    return len(basis)


def basis_first(columns: tuple[int, ...]) -> tuple[int, ...]:
    """Select the first independent columns, keeping the other columns in order."""
    basis = []
    rest = []
    for col in columns:
        if rank([*basis, col]) > len(basis):
            basis.append(col)
        else:
            rest.append(col)
    return tuple(basis + rest)


def graph(columns: tuple[int, ...]) -> list[int]:
    """List graph points in input order, using column d on the central zero."""
    d = len(columns)
    rows = list(range(1 << (d + 1)))
    for x in range(1 << (d - 1)):
        index = (x & -x).bit_length() - 1 if x else d - 1
        rows[x] |= columns[index] << (d + 1)
    return rows


def formal_dimension(points: list[int], lifts: list[int]) -> int:
    """Equal projected pair sums must agree before projecting the unit columns."""
    pairs = {}
    relations = []
    for i, j in combinations(range(len(points)), 2):
        v = lifts[i] ^ lifts[j]
        pair = (1 << i) | (1 << j)
        previous, value = pairs.setdefault(points[i] ^ points[j], (pair, v))
        if value != v:
            raise AssertionError("Two lifts of the same pair sum")
        relations.append(previous ^ pair)
    return len(points) - rank(relations)


@cache
def lengths(d: int) -> tuple[list[int], dict[int, int]]:
    """Find the minimum even length for every lifted sum, once per list size."""
    lifts = graph(tuple(1 << i for i in range(d)))
    # Translation preserves all even sums. In the translated set we may
    # pad any odd-length sum once with zero, so track only minimum sizes.
    costs = {0: 0}
    for point in lifts[1:]:
        delta = point ^ lifts[0]
        for x, n in costs.copy().items():
            y = x ^ delta
            if y not in costs or costs[y] > n + 1:
                costs[y] = n + 1
    if len(costs) != 1 << (2 * d + 1):
        raise AssertionError("Incomplete lifted span")
    return lifts, {x: n + n % 2 for x, n in costs.items()}


def check(columns: tuple[int, ...], t: int) -> Counter[int]:
    """Check the affine lift, the indicated partial shift and every kernel word."""
    d = len(columns)
    points = graph(columns)
    lifts, costs = lengths(d)
    if rank(v ^ points[0] for v in points) != d + 1 + t:
        raise AssertionError("Unexpected binary affine dimension")
    if formal_dimension(points, lifts) != 2 * d + 2:
        raise AssertionError("Unexpected formal rank including the affine bit")
    if d - t >= 2:
        shift = 1 << (d - 2)
        image = set(points)
        ends = [p for p in points if p ^ shift in image]
        if len(ends) != len(points) - 2 or rank(p ^ ends[0] for p in ends) != d + 1 + t:
            raise AssertionError("Partial shift lost span or has wrong size")

    counts = Counter()
    for word in range(1 << d):
        syndrome = 0
        for i, col in enumerate(columns):
            if word & (1 << i):
                syndrome ^= col
        if syndrome:
            continue
        weight = word.bit_count()
        expected = weight + 2 + weight % 2 if word else 0
        actual = costs[word << (d + 1)]
        if actual != expected:
            raise AssertionError((columns, word, expected, actual))
        counts[actual] += 1
    if sum(counts.values()) != 1 << (d - t):
        raise AssertionError("Incorrect kernel size")
    return counts


def main() -> None:
    """Aggregate kernel lengths across spanning subsets at each (t,d)."""
    reports = []
    for t, d in [(2, 3), *((3, d) for d in range(3, 8)), (4, 7)]:
        choices = (
            ((1, 2, 4, 8, 3, 5, 15),) if t == 4 else combinations(range(1, 1 << t), d)
        )
        totals = Counter()
        for cols in choices:
            if rank(cols) == t:
                totals.update(check(basis_first(cols), t))
        reports.append(
            {
                "t": t,
                "d": d,
                "graphs": totals[0],
                "formal_rank_including_affine_bit": 2 * d + 2,
                "partial_shift_endpoints": (1 << (d + 1)) - 2 if d - t >= 2 else None,
                "kernel_lengths_across_graphs": dict(sorted(totals.items())),
            }
        )
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
