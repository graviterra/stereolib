"""Normalize the 128-row binary graph and test the residual slice.

Arc consistency gives necessary conditions on each proposed activity
mask. Surviving domains need not extend to a compatible assignment.
"""

import json
from collections import Counter
from collections.abc import Iterable
from functools import reduce
from itertools import combinations
from operator import xor

from check_ring_ten_graph import graph_rows

FULL = 1023
GAUGE = 39
BASIS = (1, 4, 8, 32, 82)
LABELS = (39, 1024, 1063, 2048, 2087, 3072, 3111)
VALUES = range(7)
ALL = 127
SLICE = range(32)


def span(vectors: Iterable[int]) -> set[int]:
    result = {0}
    for v in vectors:
        result |= {x ^ v for x in result}
    return result


def project(row: int) -> int:
    """Keep the redundant parity bit, with the section in bits 10 and 11."""
    low = row & FULL
    return min(low, low ^ FULL) | ((row >> 13) << 10)


def input_index(row: int) -> int:
    """Clear bit one by the gauge, then omit it and the low parity bit."""
    w = project(row) & FULL
    return (w ^ (GAUGE if w & 2 else 0)) >> 2


def mode(values: Iterable[int]) -> int:
    winners = Counter(values).most_common(2)
    if len(winners) == 2 and winners[0][1] == winners[1][1]:
        raise AssertionError("Nonunique mode")
    return winners[0][0]


def normalization() -> tuple[list[int], int, list[int]]:
    """Recover the linear part from the modal derivative in each direction."""
    table = sorted(graph_rows(), key=input_index)
    if list(map(input_index, table)) != list(range(128)):
        raise AssertionError("Projection is not bijective")
    deriv = [Counter(table[x] ^ table[x ^ u] for x in range(128)) for u in range(128)]
    linear = [mode(d.elements()) for d in deriv]
    if any(
        linear[i] ^ linear[j] != linear[i ^ j] for i in range(128) for j in range(128)
    ):
        raise AssertionError("Modal shifts do not add")
    if list(map(input_index, linear)) != list(range(128)):
        raise AssertionError("Linear shifts do not lift the inputs")
    translated = [x ^ y for x, y in zip(table, linear, strict=True)]
    offset = mode(translated)
    residual = [x ^ offset for x in translated]
    support = {i for i, x in enumerate(residual) if x}
    if offset != 2087 or support != span(BASIS) or len(support) != 32:
        raise AssertionError("Unexpected residual support")
    if support != {i for i, d in enumerate(deriv) if len(d) != 8}:
        raise AssertionError("Derivative ranges do not detect the slice")
    # Outside the slice, the modal derivative is the unique shift that
    # matches all eight values of a second transverse derivative.
    transverse = set(range(128)) - support
    for i, j in combinations(transverse, 2):
        if i ^ j in support:
            continue
        for p in deriv[i]:
            count = sum(p ^ q in deriv[i ^ j] for q in deriv[j])
            if count != (8 if p == linear[i] else 2):
                raise AssertionError("Inconsistent transverse derivatives")
    units = [linear[1 << i] for i in range(7)]
    if units != [18466, 2094, 10294, 11297, 2150, 22657, 2342]:
        raise AssertionError("Unexpected linear part")
    return units, offset, residual


def slice_table(linear: list[int], residual: list[int]) -> tuple[list[int], list[int]]:
    """Use the ordered basis of the support to number its 32 points."""
    by_label = {project(x): x for x in set(residual) if x}
    if tuple(sorted(by_label)) != LABELS or len(set(residual)) != 8:
        raise AssertionError("Unexpected projected labels")
    lifts = [by_label[v] for v in LABELS]
    if lifts != [2087, 8192, 9255, 16384, 20519, 29695, 27687]:
        raise AssertionError("Unexpected lifted labels")
    if len(span(LABELS)) != 8 or len(span(lifts)) != 128 or reduce(xor, lifts) != FULL:
        raise AssertionError("Unexpected residual rank or target")
    if span(linear) & span(lifts) != {0}:
        raise AssertionError("Residual and linear spans overlap")
    points = [
        reduce(xor, (b for j, b in enumerate(BASIS) if i >> j & 1), 0) for i in SLICE
    ]
    values = [lifts.index(residual[x]) for x in points]
    expected = "03102665466505501005652664565005"
    if values != list(map(int, expected)):
        raise AssertionError("Unexpected five-bit residual table")
    return values, lifts


def compatibility(f: list[int]) -> list[list[int]]:
    """For each direction and first label, store the allowed second labels."""
    allowed = [[ALL] * 7 for _ in SLICE]
    for u in range(1, 32):
        observed = {}
        for i in SLICE:
            a, b = f[i], f[i ^ u]
            if a != b:
                v = LABELS[a] ^ LABELS[b]
                pair = {a, b}
                if observed.setdefault(v, pair) != pair:
                    raise AssertionError("Inconsistent lifted pair")
        for a, b in combinations(VALUES, 2):
            previous = observed.get(LABELS[a] ^ LABELS[b])
            if previous and previous != {a, b}:
                allowed[u][a] &= ~(1 << b)
                allowed[u][b] &= ~(1 << a)
    return allowed


def consistent(domains: list[int], allowed: list[list[int]]) -> bool:
    """Delete a value only if some other position admits no compatible value."""
    changed = True
    while changed:
        changed = False
        for i in SLICE:
            for j in SLICE:
                if i == j:
                    continue
                possible = sum(1 << a for a in VALUES if allowed[i ^ j][a] & domains[j])
                narrowed = domains[i] & possible
                if not narrowed:
                    return False
                if narrowed != domains[i]:
                    domains[i] = narrowed
                    changed = True
    return True


def check_masks(
    f: list[int], allowed: list[list[int]], translate: list[int]
) -> list[int]:
    """Enumerate all nonempty active sets and every one-point test on X."""
    survivors = []
    for mask in range(1, 128):
        domains = [(mask if mask >> v & 1 else 0) ^ (1 << v) for v in f]
        if consistent(domains, allowed):
            survivors.append(mask)
            if mask == ALL and domains != [ALL ^ (1 << v) for v in f]:
                raise AssertionError("Unexpected all-active domains")
            if mask == 10 and domains != [1 << ({1: 3, 3: 1}.get(v, v)) for v in f]:
                raise AssertionError("Mask 10 did not force the swap")
    if survivors != [10, ALL]:
        raise AssertionError("Unexpected surviving masks")
    for i in translate:
        for k in range(1, 6):
            domains = [ALL ^ (1 << v) for v in f]
            domains[i] &= 1 << k
            if consistent(domains, allowed):
                raise AssertionError(f"Unexpected label {k} at {i}")
    return survivors


def main() -> None:
    linear, offset, residual = normalization()
    f, lifts = slice_table(linear, residual)
    allowed = compatibility(f)
    directions = (3, 12, 17)
    subgroup = {i for i in SLICE if f[i] == 0}
    if subgroup != span(directions) or len(subgroup) != 8:
        raise AssertionError("Incorrect zero-label fiber")
    translate = sorted(1 ^ i for i in subgroup)
    if translate != [1, 2, 13, 14, 16, 19, 28, 31]:
        raise AssertionError("Incorrect translate X")
    colors = [f[i] for i in translate]
    if colors != [3, 1, 5, 5, 1, 5, 5, 5] or colors.count(5) != 5:
        raise AssertionError("Incorrect color count on X")
    witnesses = {}
    for u in directions:
        pairs = [
            (i, i ^ u)
            for i in SLICE
            if i < (i ^ u) and LABELS[f[i]] ^ LABELS[f[i ^ u]] == 3072
        ]
        if len(pairs) != 1 or allowed[u][0] & (1 << 6):
            raise AssertionError("Labels 0 and 6 must not mix along X generators")
        if {f[i] for i in pairs[0]} not in ({1, 3}, {2, 4}):
            raise AssertionError("Unexpected pair on a generator")
        witnesses[u] = pairs[0]
    print(
        json.dumps(
            {
                "linear_lifts": linear,
                "offset": offset,
                "slice_basis": BASIS,
                "projected_labels": LABELS,
                "lifted_labels": lifts,
                "residual_indices": f,
                "surviving_masks": check_masks(f, allowed, translate),
                "X": translate,
                "original_colors_on_X": colors,
                "forbidden_pair_witnesses": witnesses,
                "excluded_on_X_when_all_active": list(range(1, 6)),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
