"""Finite checks for a parity class projected from a real affine equation.

Visible coordinates are signs. Hidden coordinates are bits, least significant
first. All solutions have equal mass in the exact covariance calculation.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod

Row = tuple[int, ...]


def solutions(n: int, target: int) -> tuple[int, list[Row]]:
    """Enumerate both cubes and test each visible fiber against its product."""
    levels = (n + 1) // 2
    h = (levels - 1).bit_length()
    delta = int(n % 2 == 0)
    by_count = defaultdict(list)
    for bits in product((0, 1), repeat=h):
        rhs = delta + 2 * sum(b << j for j, b in enumerate(bits))
        by_count[rhs].append(bits)
    rows = []
    for signs in product((-1, 1), repeat=n):
        # The prescribed product becomes -1 after switching the first sign.
        transformed = (-target * signs[0], *signs[1:])
        choices = by_count.get(transformed.count(1), ())
        if len(choices) != int(prod(signs) == target):
            raise AssertionError(("incorrect fiber", n, target, signs, choices))
        rows.extend(signs + bits for bits in choices)
    if len(rows) != 1 << (n - 1) or len({row[n:] for row in rows}) != levels:
        raise AssertionError(("incorrect counts", n, target))
    if not (1 << (h - 1)) < levels <= (1 << h):
        raise AssertionError(("incorrect hidden dimension", n, h))
    return h, rows


def missing_bits(n: int, h: int) -> list[int]:
    """Predict exactly which hidden bits lack all visible covariance edges."""
    return [j for j in range(h) if n % (2 ** (j + 2)) == 2 ** (j + 1)]


def covariance_graph(n: int, rows: list[Row]) -> list[int]:
    """Check connectivity and all visible edges of each hidden bit."""
    columns = list(zip(*rows, strict=True))
    totals = list(map(sum, columns))
    neighbors = [set() for _ in columns]
    for i, j in combinations(range(len(columns)), 2):
        moment = sum(a * b for a, b in zip(columns[i], columns[j], strict=True))
        if len(rows) * moment != totals[i] * totals[j]:
            if j < n:
                raise AssertionError(("visible covariance", n, i, j))
            neighbors[i].add(j)
            neighbors[j].add(i)
    reached = {0}
    stack = [0]
    while stack:
        fresh = neighbors[stack.pop()] - reached
        reached.update(fresh)
        stack.extend(fresh)
    if len(reached) != len(columns):
        raise AssertionError(("disconnected", n, neighbors))
    visible = set(range(n))
    missing = []
    for j in range(n, len(columns)):
        adjacent = visible & neighbors[j]
        if not adjacent:
            missing.append(j - n)
        elif adjacent != visible:
            raise AssertionError(("partial visible neighborhood", n, j, adjacent))
    return missing


def binomial_check() -> Counter[str]:
    """Sum the switched visible signs by positive count, without building the cube.

    At count k the sum over visible coordinates is 2k-n. Symmetry makes
    each coordinate's moment equal, and each visible sign has mean zero.
    Switching a coordinate back changes only the sign of its covariance.
    """
    counts = Counter()
    for n in range(3, 257):
        h = ((n - 1) // 2).bit_length()
        delta = (n + 1) % 2
        moments = [0] * h
        for k in range(delta, n + 1, 2):
            index = (k - delta) // 2
            contribution = comb(n, k) * (2 * k - n)
            for j in range(h):
                if index & (1 << j):
                    moments[j] += contribution
        missing = [j for j, moment in enumerate(moments) if not moment]
        if missing != missing_bits(n, h):
            raise AssertionError(("binomial prediction", n, moments, missing))
        counts["sizes"] += 1
        counts["bits"] += h
        counts["zero_covariances"] += len(missing)
    return counts


def construction() -> dict:
    """Test both targets at each size and record the triene with E positive and Z negative."""
    total = 0
    cases = 0
    exceptional = []
    triene = []
    for n, target in product(range(3, 17), (-1, 1)):
        h, rows = solutions(n, target)
        missing = covariance_graph(n, rows)
        if missing != missing_bits(n, h):
            raise AssertionError(("visible prediction", n, target, missing))
        if missing:
            exceptional.append((n, target, missing))
        cases += 1
        total += len(rows)
        if n == 3 and target == -1:
            triene = [{"signs": row[:n], "bits": row[n:]} for row in rows]
        if len(rows[0]) != n + h:
            raise AssertionError(("wrong dimension", n, h))
    return {
        "connected_graphs": cases,
        "lifted_solutions": total,
        "missing_edges_n_target_hidden_bits": exceptional,
        "triene_E_positive_Z_negative": triene,
    }


def fits_counter(weights: Row, parity: int, capacity: int) -> bool:
    """Check the normalized no-gap, oddness and capacity conditions."""
    divisor = gcd(*weights)
    normalized = tuple(w // divisor for w in weights)
    if normalized[0] != 1:
        return False
    total = 0
    for w in normalized:
        if w % 2 == 0 or w > total + 1:
            return False
        total += w
    return (total - parity) // 2 + 1 <= capacity


def rigidity() -> Counter[str]:
    """Compare even and odd subset scores for each sorted positive weight list."""
    counts = Counter()
    for n in range(3, 9):
        capacity = 1 << ((n - 1) // 2).bit_length()
        for weights in combinations_with_replacement(range(1, 7), n):
            scores = [0]
            for w in weights:
                scores += [s + w for s in scores]
            levels = (set(), set())
            for mask, score in enumerate(scores):
                levels[mask.bit_count() % 2].add(score)
            counts["parity_cases"] += 2
            disjoint = levels[0].isdisjoint(levels[1])
            for parity, accepted in enumerate(levels):
                feasible = disjoint and len(accepted) <= capacity
                if feasible != fits_counter(weights, parity, capacity):
                    raise AssertionError(
                        ("capacity", weights, parity, capacity, levels)
                    )
                if feasible:
                    counts["minimum_budget"] += 1
                    counts["nonconstant_budget"] += weights[0] != weights[-1]
                if not disjoint:
                    continue
                counts["disjoint"] += 1
                if len(accepted) < (n + 1) // 2:
                    raise AssertionError(("too few levels", weights, parity))
                if len(accepted) == (n + 1) // 2:
                    counts["sharp"] += 1
                    if weights[0] != weights[-1]:
                        raise AssertionError(("unequal weights", weights, parity))
    if (counts["parity_cases"], counts["disjoint"], counts["sharp"]) != (
        5950,
        1276,
        54,
    ):
        raise AssertionError(("unexpected coverage", counts))
    return counts


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "construction": construction(),
                "binomial": binomial_check(),
                "rigidity": rigidity(),
            },
            sort_keys=True,
        )
    )
