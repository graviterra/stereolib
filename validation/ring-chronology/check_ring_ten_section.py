"""A local 32-point control in the folded even ten-cube.

The rows satisfy the clique and four-relation tests. This is not a
realization by a sign model and asserts no global extremality.
"""

import json
from collections import Counter
from itertools import combinations

# Keep the original ten-star in the first ten positions. Choosing the
# representative without the top bit changes its last point from 513 to 510.
FULL = (1 << 10) - 1
STAR = tuple(1 ^ (1 << i) for i in range(10))
OTHER = (
    108,
    119,
    154,
    170,
    178,
    184,
    204,
    215,
    228,
    278,
    303,
    308,
    330,
    354,
    377,
    399,
    404,
    423,
    429,
    450,
    473,
    497,
)
ROWS = tuple(min(x, FULL ^ x) for x in STAR + OTHER)
SPACE = {x for x in range(1 << 9) if x.bit_count() % 2 == 0}


def components() -> list[int]:
    """A closed neighborhood must be the same at every point in it."""
    neighborhoods = {
        x: frozenset(y for y in ROWS if (x ^ y).bit_count() in (0, 2, 8)) for x in ROWS
    }
    if any(
        neighborhoods[y] != group for group in neighborhoods.values() for y in group
    ):
        raise AssertionError("An induced path on three points")
    return sorted(map(len, set(neighborhoods.values())), reverse=True)


def lift() -> tuple[int, int, int]:
    """Reduce formal row sums modulo all binary four-point relations."""
    pivots: dict[int, int] = {}

    def reduce_mask(v: int) -> int:
        for bit in sorted(pivots, reverse=True):
            if v & bit:
                v ^= pivots[bit]
        return v

    relations = 0
    for i, j, k, l in combinations(range(len(ROWS)), 4):
        if ROWS[i] ^ ROWS[j] ^ ROWS[k] ^ ROWS[l]:
            continue
        relations += 1
        residual = reduce_mask((1 << i) | (1 << j) | (1 << k) | (1 << l))
        if residual:
            pivots[1 << (residual.bit_length() - 1)] = residual
    # Relations have even weight. Retain the resulting affine bit.
    dimension = len(ROWS) - len(pivots)
    target = reduce_mask((1 << len(STAR)) - 1)
    # After each step, costs are minimum subset sizes using the rows so far.
    costs = {0: 0}
    for i in range(len(ROWS)):
        point = reduce_mask(1 << i)
        for v, cost in costs.copy().items():
            costs[v ^ point] = min(costs.get(v ^ point, len(ROWS) + 1), cost + 1)
    if len(costs) != 1 << dimension:
        raise AssertionError("Incomplete lift enumeration")
    return relations, dimension, costs[target]


def avoiding(missing: set[int]) -> list[int]:
    """Extend each subspace by every eligible coset, deduplicating at each rank."""
    spaces = {frozenset({0})}
    counts = []
    while spaces:
        counts.append(len(spaces))
        spaces = {
            space | coset
            for space in spaces
            for x in missing - space
            if (coset := frozenset(x ^ y for y in space)) <= missing
        }
    return counts


def main() -> None:
    """Verify the local witness and emit its exact statistics."""
    if len(set(ROWS)) != 32 or not set(ROWS) <= SPACE:
        raise AssertionError("Invalid folded section")
    sizes = components()
    relations, dimension, shortest = lift()
    differences = Counter(x ^ y for x, y in combinations(ROWS, 2))
    counts = avoiding(SPACE - {0} - differences.keys())
    if sizes != [10, 4, 4, 3, 3, 3, 3, 2] or (dimension, shortest) != (13, 10):
        raise AssertionError("Unexpected section or lift")
    if counts != [1, 27, 4]:
        raise AssertionError("Unexpected avoiding subspaces")
    report = {
        "folded_rows": ROWS,
        "clique_sizes": sizes,
        "four_point_relations": relations,
        "lift_dimension_including_affine_bit": dimension,
        "shortest_target_length": shortest,
        "nonzero_differences": len(differences),
        "difference_multiplicities": dict(
            sorted(Counter(differences.values()).items())
        ),
        "avoiding_subspaces_by_dimension": counts,
        "maximum_avoiding_dimension": len(counts) - 1,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
