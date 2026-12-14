"""A 128-row binary graph with a length-ten class in its formal lift.

The ten low bits store an unfolded even mask. Bits 10 through 12 label
the lift, and bits 13 and 14 index four parallel sections. This checks
binary relations and lengths only, without assuming a real sign model.
"""

import json
from collections import Counter
from itertools import combinations

from check_ring_ten_cover import ALL, GROUPS, W, proj, rank

GAUGE = 39
# fmt: off
SECTIONS = (
    (0, 129, 257, 3, 513, 5, 9, 6540, 17, 1302, 1558, 7579, 1054, 33, 4514, 4770,
     4266, 2351, 5300, 5557, 5813, 5303, 3384, 5309, 65, 6596, 6348, 7635, 1110,
     7387, 4322, 2407, 2159, 3440, 5365, 3192),
    (3112, 6125, 2111, 3168, 1102, 2167, 89, 7307, 1870, 6300, 7363, 5357, 6356,
     4346, 3360, 1294, 2359, 281, 1350, 329, 337, 344, 347, 377, 7555, 5549, 6548,
     4538, 5605, 5615, 5612, 4594),
    (2091, 3132, 2147, 77, 3188, 1114, 1882, 6280, 845, 7327, 6336, 4334, 7383,
     5369, 2339, 269, 3380, 1306, 325, 332, 335, 1362, 6528, 4526, 7575, 5561, 4582,
     461, 5617, 5627, 5624),
    (1034, 20, 23, 29, 1090, 3180, 85, 2171, 5283, 5280, 5289, 4286, 5345, 7375,
     4342, 6360, 1282, 3372, 277, 2363, 3428, 2419, 5537, 7567, 4534, 6552, 7623,
     6608, 1538),
)
# fmt: on


def binary(x: int) -> int:
    """Delete the redundant low parity bit, then append the two section bits."""
    return (proj(x) >> 1) | ((x >> 13) << 8)


def graph_rows() -> list[int]:
    """Check that projection onto W modulo the gauge is bijective."""
    base = {x | (a << 10) for a, group in enumerate(GROUPS) for x in group}
    if set(SECTIONS[0]) != base | {257, 513}:
        raise AssertionError("Unexpected extension of the 34-row section")
    rows = [x | (tag << 13) for tag, group in enumerate(SECTIONS) for x in group]
    if len(rows) != 128 or any((x & ALL).bit_count() % 2 for x in rows):
        raise AssertionError("Expected 128 even masks")
    image = {min(proj(x), proj(x) ^ GAUGE) for x in rows}
    if len(image) != 128 or image != {min(x, x ^ GAUGE) for x in W}:
        raise AssertionError("Missing or repeated input")
    if not {1 ^ (1 << j) for j in range(10)} <= set(rows):
        raise AssertionError("Missing anchor row")
    return rows


def pair_lifts(rows: list[int]) -> tuple[set[int], int]:
    """Compute the affine Freiman quotient from equal binary pair sums."""
    pairs = {}
    relations = []
    for i, j in combinations(range(len(rows)), 2):
        v = rows[i] ^ rows[j]
        formal = (1 << i) | (1 << j)
        # Comparing with one representative generates all pair equalities.
        first, lift = pairs.setdefault(binary(v), (formal, v))
        if lift != v:
            raise AssertionError("A binary pair sum has inconsistent lifts")
        relations.append(first ^ formal)
    dimension = len(rows) - rank(relations)
    if dimension != 15 or dimension != rank(x | (1 << 15) for x in rows):
        raise AssertionError("Displayed coordinates miss a formal lift")
    return {v for _, v in pairs.values()} | {0}, dimension


def even_lengths(rows: list[int]) -> dict[int, int]:
    """Minimize subset length, then pad odd lengths with the available zero."""
    costs = {0: 0}
    for x in rows:
        for v, cost in costs.copy().items():
            costs[v ^ x] = min(costs.get(v ^ x, len(rows) + 1), cost + 1)
    return {v: n + n % 2 for v, n in costs.items()}


def partial_shift(rows: list[int]) -> dict[str, int]:
    """Check the prime number of shift pairs and their full affine span."""
    shift = 428
    points = set(map(binary, rows))
    ends = {x for x in points if x ^ shift in points}
    base = min(ends)
    dimension = rank(x ^ base for x in ends)
    if len(ends) != 122 or dimension != 10 or len(ends) == len(points):
        raise AssertionError("Unexpected partial shift")
    return {
        "direction": shift,
        "unordered_pairs": len(ends) // 2,
        "endpoint_affine_dimension": dimension,
        "pairs_for_a_period": len(points) // 2,
    }


def main() -> None:
    """Check the complete length distribution and emit a deterministic report."""
    rows = graph_rows()
    ranks = rank(map(binary, rows)), rank(rows)
    if ranks != (10, 14):
        raise AssertionError("Unexpected binary or lifted rank")
    pairs, dimension = pair_lifts(rows)
    four = {x ^ y for x in pairs for y in pairs}
    lengths = even_lengths(rows)
    if len(lengths) != 1 << ranks[1] or (len(pairs), len(four)) != (965, 7504):
        raise AssertionError("Unexpected sum counts")
    if pairs != {v for v, n in lengths.items() if n <= 2} or four != {
        v for v, n in lengths.items() if n <= 4
    }:
        raise AssertionError("Pair sums and minimum lengths disagree")
    kernel = {v: n for v, n in lengths.items() if not binary(v)}
    distribution = Counter(kernel.values())
    if distribution != {0: 1, 6: 14, 10: 1} or kernel[ALL] != 10:
        raise AssertionError("Unexpected kernel spectrum")
    print(
        json.dumps(
            {
                "rows": len(rows),
                "partial_shift": partial_shift(rows),
                "section_sizes": list(map(len, SECTIONS)),
                "gauge": GAUGE,
                "binary_rank": ranks[0],
                "lift_rank": ranks[1],
                "formal_rank_including_affine_bit": dimension,
                "pair_sums_including_zero": len(pairs),
                "four_sums_including_zero": len(four),
                "target_minimum_even_length": kernel[ALL],
                "kernel_dimension": ranks[1] - ranks[0],
                "kernel_minimum_even_lengths": dict(sorted(distribution.items())),
                "all_minimum_even_lengths": dict(
                    sorted(Counter(lengths.values()).items())
                ),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
