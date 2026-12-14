"""Test partitions into seven binary subcubes using at most six active slots.

Colors are the nonzero three-bit vectors. Each slot fixes a bit for the
colors outside some proper subspace. On a common fixed slot a pair must
disagree, and a zero-sum quartet must have odd parity, each on at least
one such slot. These are the only sign constraints imposed here.
"""

import json
from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb

COLORS = range(1, 8)
PAIRS = tuple(combinations(COLORS, 2))
QUARTETS = tuple(
    (a, b, c, d) for a, b, c, d in combinations(COLORS, 4) if a ^ b ^ c ^ d == 0
)
TESTS = tuple(sum(1 << x for x in group) for group in PAIRS + QUARTETS)
PAIR_BITS = (1 << len(PAIRS)) - 1
ALL_BITS = (1 << len(TESTS)) - 1
FAILURES = ("volume", "missing_pair", "missing_quartet", "pair_signs", "joint_signs")


def active_masks() -> list[int]:
    """Enumerate complements of proper subspaces by testing XOR closure."""
    result = []
    for mask in range(2, 256, 2):  # Color zero is always inactive.
        subspace = [v for v in range(8) if not (mask >> v & 1)]
        if all(x ^ y in subspace for x in subspace for y in subspace):
            result.append(mask)
    return result


def possible_hits(mask: int) -> tuple[int, set[int]]:
    """Encode which tests one slot can witness simultaneously."""
    common = {1 << j: test for j, test in enumerate(TESTS) if test & mask == test}
    hits = set()
    # Try every assignment. Complementing all bits gives the same hits.
    bits = mask
    while True:
        hits.add(
            sum(flag for flag, test in common.items() if (test & bits).bit_count() % 2)
        )
        if not bits:
            return sum(common), hits
        bits = (bits - 1) & mask


def can_cover(slots: tuple[int, ...], hits: dict[int, set[int]], required: int) -> bool:
    """Combine the attainable unions of tests witnessed by each half."""

    def unions(half: tuple[int, ...]) -> set[int]:
        states = {0}
        for mask in half:
            states = {a | (b & required) for a in states for b in hits[mask]}
        return states

    middle = len(slots) // 2
    left = unions(slots[:middle])
    right = unions(slots[middle:])
    return any(a | b == required for a in left for b in right)


def census(
    size: int, masks: list[int], common: dict[int, int], hits: dict[int, set[int]]
) -> dict[str, int]:
    """Use integer volumes, then record the first failed necessary condition."""
    counts = Counter()
    for slots in combinations_with_replacement(masks, size):
        fixed = [sum(m >> color & 1 for m in slots) for color in COLORS]
        if sum(1 << (size - count) for count in fixed) != 1 << size:
            counts["volume"] += 1
            continue
        covered = 0
        for mask in slots:
            covered |= common[mask]
        if covered & PAIR_BITS != PAIR_BITS:
            counts["missing_pair"] += 1
        elif covered != ALL_BITS:
            counts["missing_quartet"] += 1
        elif not can_cover(slots, hits, PAIR_BITS):
            counts["pair_signs"] += 1
        elif not can_cover(slots, hits, ALL_BITS):
            counts["joint_signs"] += 1
        else:
            raise AssertionError(f"Unexpected feasible slot masks {slots}")
    if sum(counts.values()) != comb(len(masks) + size - 1, size):
        raise AssertionError("Incomplete multiset count")
    return {reason: counts[reason] for reason in FAILURES}


def main() -> None:
    masks = active_masks()
    sizes = Counter(map(int.bit_count, masks))
    if sizes != {4: 7, 6: 7, 7: 1} or len(TESTS) != 28:
        raise AssertionError("Incorrect slot or test inventory")
    common = {}
    hits = {}
    for mask in masks:
        common[mask], hits[mask] = possible_hits(mask)
    # Positive control for the sign search alone, without the volume test.
    # Five units, zero and all ones distinguish pairs and have no zero quartet.
    if not can_cover((254,) * 5, hits, ALL_BITS):
        raise AssertionError("Sign control lost")
    by_size = [census(size, masks, common, hits) for size in range(7)]
    totals = {reason: sum(row[reason] for row in by_size) for reason in FAILURES}
    print(
        json.dumps(
            {
                "slots_by_active_colors": dict(sizes),
                "multisets": sum(totals.values()),
                "first_failure_by_slot_count": by_size,
                "first_failure_totals": totals,
                "survivors": 0,
            },
            sort_keys=True,
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
