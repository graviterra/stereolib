"""Finite midpoint and four-arm checks, independent of the ring reduction.

Use all increasing weight lists of lengths 1..6 from 1..16 and all assignments
of their positions to L and R, including empty sides. Bit i selects weight i.
The conclusions depend on the weights alone, so check them once per list
admitting at least one split. Count the splits separately.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations
from math import comb

Weights = tuple[int, ...]
LIMIT = 16
MAX_SIZE = 6
EXAMPLE = (1, 2, 4, 7, 13)


def midpoints(
    weights: Weights, buckets: dict[int, list[int]], masks: set[int]
) -> tuple[int, list[dict[str, object]]]:
    """Check the two lower bounds and find untied witnesses by score lookup."""
    span = {0}
    for mask in masks:
        span |= {v ^ mask for v in span}
    singles = {x: vertices[0] for x, vertices in buckets.items() if len(vertices) == 1}
    size = 1 << len(weights)
    if len(singles) * len(span) < size or len(singles) ** 2 < size:
        raise AssertionError(("untied bound", weights, len(span), len(singles)))
    witnesses = []
    for x, pair in sorted(buckets.items()):
        if len(pair) == 1:
            continue
        for a, u in singles.items():
            b = 2 * x - a
            if a < b and b in singles and (u ^ singles[b]) in span:
                witnesses.append(
                    {
                        "score": x,
                        "tie": pair,
                        "scores": [a, b],
                        "vertices": [u, singles[b]],
                    }
                )
                break
        else:
            raise AssertionError(("no midpoint", weights, x, pair))
    return len(span).bit_length() - 1, witnesses


def scan() -> dict[str, object]:
    """Enumerate all ordered side assignments by specifying the left mask."""
    counts = Counter()
    ranks = Counter()
    example = {}
    for m in range(1, MAX_SIZE + 1):
        full = (1 << m) - 1
        for weights in combinations(range(1, LIMIT + 1), m):
            counts["lists"] += 1
            counts["splits"] += full + 1
            values = [0]
            for w in weights:
                values += [x + w for x in values]
            buckets = defaultdict(list)
            for vertex, score in enumerate(values):
                buckets[score].append(vertex)
            if any(len(v) > 2 for v in buckets.values()):
                continue
            masks = {v[0] ^ v[1] for v in buckets.values() if len(v) == 2}
            left = [
                lmask
                for lmask in range(full + 1)
                if all(
                    (mask & lmask).bit_count() % 2
                    and (mask & (full ^ lmask)).bit_count() % 2
                    for mask in masks
                )
            ]
            if not left:
                continue
            rank, witnesses = midpoints(weights, buckets, masks)
            if len(left) != 1 << (m - rank):
                raise AssertionError(("split count", weights, rank, left))
            ranks[rank] += 1
            counts["accepted_lists"] += 1
            counts["accepted_splits"] += len(left)
            counts["ties_by_list"] += len(witnesses)
            counts["ties_by_split"] += len(witnesses) * len(left)
            if masks:
                counts["tied_lists"] += 1
                counts["tied_splits"] += len(left)
            if weights == EXAMPLE:
                example = {
                    "weights": weights,
                    "left_mask": left[0],
                    "rank": rank,
                    "witnesses": witnesses,
                }
    if (
        not example
        or not ranks[5]
        or counts["lists"] != sum(comb(LIMIT, m) for m in range(1, MAX_SIZE + 1))
    ):
        raise AssertionError(("incomplete scan", counts, ranks))
    return {"counts": counts, "lists_by_tie_rank": ranks, "example": example}


def pin_holes() -> dict[str, int]:
    """Check all antichains of nonempty proper four-arm subsets, including none."""
    counts = Counter()
    for bits in range(1 << 14):
        family = {i + 1 for i in range(14) if bits >> i & 1}
        if any(a & b in (a, b) for a, b in combinations(family, 2)):
            continue
        common = absent = 15
        for a in family:
            common &= a
            absent &= 15 ^ a
        unpaired = sum((15 ^ a) not in family for a in family)
        lhs = 2 * (common.bit_count() + absent.bit_count())
        rhs = unpaired + 4 * (2 - len(family))
        if lhs < rhs:
            raise AssertionError(("pin holes", family, lhs, rhs))
        counts["antichains"] += 1
        counts["equalities"] += lhs == rhs
    if counts["antichains"] != 166:
        raise AssertionError(("antichain count", counts))
    return dict(counts)


if __name__ == "__main__":
    print(
        json.dumps(
            {"midpoints": scan(), "pin_holes": pin_holes()}, sort_keys=True, indent=2
        )
    )
