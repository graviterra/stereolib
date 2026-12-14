"""An exact real sign table with three hidden bits and a shortest octet.

All real sign solutions are recovered by rational elimination, independently
of the proof via Fourier coefficients. Binary words refer to physical arms.
Lift coordinates refer to four slot indicators and eight central indicators.
"""

import json
from collections import Counter
from fractions import Fraction
from itertools import product
from math import lcm

A = range(8)
POSITIONS = tuple(product(range(4), range(2), A))
CUBE = (0, 1, 3, 4, 5, 6, 7, 2)
SLOTS = tuple(sum(1 << i for i in range(64) if i // 16 == j) for j in range(4))
CENTRAL = tuple(
    sum(
        1 << i
        for i, (j, b, h) in enumerate(POSITIONS)
        if (b + (h & a).bit_count() + ((CUBE[a] << 1) >> j)) % 2
    )
    for a in A
)


def xor_span(rows: tuple[int, ...]) -> list[int]:
    words = [0]
    for row in rows:
        words += [w ^ row for w in words]
    return words


def real_signs(basis: tuple[int, ...]) -> set[int]:
    """Project to independent arm positions, enumerate signs, and lift back."""
    rows = [[Fraction(w >> i & 1) for i in range(64)] for w in basis]
    for j, row in enumerate(rows):
        p = next(i for i, x in enumerate(row) if x)
        pivot = [x / row[p] for x in row]
        for k, other in enumerate(rows):
            if k == j:
                rows[k] = pivot
            elif other[p]:
                rows[k] = [x - other[p] * y for x, y in zip(other, pivot, strict=True)]
    scale = lcm(*(x.denominator for row in rows for x in row))
    columns = [tuple(int(scale * x) for x in col) for col in zip(*rows, strict=True)]
    result = set()
    for signs in product((1, -1), repeat=len(rows)):
        mask = 0
        for i, col in enumerate(columns):
            v = sum(x * y for x, y in zip(signs, col, strict=True))
            if abs(v) != scale:
                break
            if v < 0:
                mask |= 1 << i
        else:
            result.add(mask)
    return result


def observations() -> tuple[tuple[int, int], ...]:
    """A cycle on the slots and a fifth pair in slot 0, all on disjoint arms."""
    return tuple(
        (POSITIONS.index((j, 0, h)), POSITIONS.index((k, int(h >= 3), h)))
        for h, (j, k) in enumerate(((0, 1), (1, 2), (2, 3), (3, 0), (0, 0)))
    )


def reading(w: int, pairs: tuple[tuple[int, int], ...]) -> int:
    return sum(((w >> i ^ w >> j) & 1) << k for k, (i, j) in enumerate(pairs))


def minor(rows: tuple[int, ...], indices: tuple[int, ...]) -> int:
    """Absolute determinant of the selected square indicator matrix."""
    size = len(indices)
    if len(rows) != size:
        raise ValueError("Expected a square minor")
    matrix = [[Fraction(row >> i & 1) for i in indices] for row in rows]
    det = Fraction(1)
    for k in range(size):
        pivot = next((j for j in range(k, size) if matrix[j][k]), None)
        if pivot is None:
            return 0
        matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
        det *= matrix[k][k]
        for j in range(k + 1, size):
            factor = matrix[j][k] / matrix[k][k]
            for i in range(k + 1, size):
                matrix[j][i] -= factor * matrix[k][i]
    if det.denominator != 1:
        raise AssertionError("Nonintegral determinant")
    return abs(det.numerator)


def matched(actual: set[int], basis: tuple[int, ...]) -> dict:
    """Two 64-sign models agreeing even on all ten observed positions."""
    original = (0, 16, 32, 48, 8)
    copies = (15, 31, 47, 63, 14)
    read = tuple(zip(original, copies[1:] + copies[:1], strict=True))

    def project(w: int) -> int:
        return sum((w >> i & 1) << j for j, i in enumerate(original))

    def duplicate(w: int) -> int:
        for i, k in zip(original, copies, strict=True):
            w = (w & ~(1 << k)) | ((w >> i & 1) << k)
        return w

    changed = tuple(map(duplicate, basis))
    first = real_signs(changed)
    if first != set(map(duplicate, actual)) or len(set(xor_span(changed))) != 256:
        raise AssertionError("Replacing five arms changed the sign table or rank")

    # Constrain three disjoint output pairs by x0 + x1 + xj = 2u + v.
    # Positions outside the original ten and these six copy x0.
    second = set()
    for x in product((1, -1), repeat=5):
        w = sum((value < 0) << i for i, value in zip(original, x, strict=True))
        w = duplicate(w)
        for i in range(64):
            if i not in original + copies:
                w |= (x[0] < 0) << i
        for j in (2, 3, 4):
            [(u, v)] = [
                (u, v)
                for u, v in product((1, -1), repeat=2)
                if x[0] + x[1] + x[j] == 2 * u + v
            ]
            i = 2 * j - 3  # (1,2), (3,4), (5,6)
            w = (w & ~(3 << i)) | ((u < 0) << i) | ((v < 0) << (i + 1))
        second.add(w)
    observed = Counter(range(32))
    for table in (first, second):
        if Counter(map(project, table)) != observed or any(
            duplicate(w) != w for w in table
        ):
            raise AssertionError("Different observed orientations")
        if Counter(reading(w, read) for w in table) != {
            n: 2 for n in range(32) if n.bit_count() % 2 == 0
        }:
            raise AssertionError("Pair readings changed")
    independent = []
    span = {0}
    for row in sorted(second):
        if row not in span:
            independent.append(row)
            span |= {row ^ w for w in span}
    if len(independent) != 8 or real_signs(tuple(independent)) != second:
        raise AssertionError("Incorrect comparison rank or sign table")
    # The same minor certifies the full quotient in both cubic versions.
    indices = (12, 18, 42, 48, 36, 53, 10, 21, 32, 0, 11, 8)
    basic = {project(w): w for w in second}
    generators = tuple(basic[i] for i in (1, 2, 4, 8, 16, 5, 9, 17))
    minors = [minor(rows, indices) for rows in (basis, changed)]
    minors.append(minor(generators, original + (1, 3, 5)))
    if minors != [16, 16, 1]:
        raise AssertionError("Incorrect lattice index certificates")

    # Rewire the two blocks into one cycle and observe all ten products.
    inputs = original + tuple(64 + i for i in original)
    outputs = copies + tuple(64 + i for i in copies)
    cycle = tuple(zip(inputs, outputs[1:] + outputs[:1], strict=True))
    for left in (first, second):
        for right in (first, second):
            words = Counter(reading(x | y << 64, cycle) for x in left for y in right)
            if words != {n: 2 for n in range(1024) if n.bit_count() % 2 == 0}:
                raise AssertionError("Unexpected two-block observations")
    return {
        "absolute_minors_original_changed_comparison": minors,
        "two_block_even_words": 512,
        "arms_each": 64,
        "pairs_zero_based": read,
        "identical_observed_patterns": len(observed),
        "ranks_binary": [8, 8],
        "ranks_real": [len(changed), len(independent)],
    }


def verify() -> dict:
    basis = SLOTS + CENTRAL
    reduction = xor_span(basis)
    lifts = [*range(16), *(x ^ (1 << (4 + a)) for a in A for x in (0, 15))]
    expected = {reduction[u] for u in lifts}
    actual = real_signs(basis)
    if expected != actual or len(actual) != 32 or len(set(reduction)) != 256:
        raise AssertionError("Incorrect sign space or rank")
    pairs = observations()
    counts = Counter(reading(w, pairs) for w in actual)
    if len({i for p in pairs for i in p}) != 10 or counts != {
        w: 2 for w in range(32) if w.bit_count() % 2 == 0
    }:
        raise AssertionError("The five pairs do not give the claimed readings")
    # Both orientations and the zero generator are present. A bit in
    # position 12 records the parity of the number of rows used.
    distance = {0: 0}
    frontier = {0}
    depth = 0
    while frontier:
        frontier = {u ^ v ^ 4096 for u in frontier for v in lifts} - distance.keys()
        depth += 1
        distance.update(dict.fromkeys(frontier, depth))
    if len(distance) != 8192:
        raise AssertionError("Incomplete lifted space")
    spectrum = Counter(distance[u] for u, w in enumerate(reduction) if w == 0)
    if spectrum != {0: 1, 6: 14, 8: 1} or distance[4080] != 8:
        raise AssertionError("Incorrect minima for the kernel")
    return {
        "arms": len(POSITIONS),
        "pairs_zero_based": pairs,
        "rank_real": len(basis),
        "rank_binary_unpinned": len(set(reduction)).bit_length() - 1,
        "oriented_solutions": len(actual),
        "even_words": len(counts),
        "minima": dict(sorted(spectrum.items())),
        "matched_comparison": matched(actual, basis),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
