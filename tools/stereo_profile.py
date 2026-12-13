"""Sharp comparison order over all finite actions for a fixed count profile.

Pass the indexed counts in state order, including zeros. The constructed
action and two count tables may be written to a JSON file for the ring
encoder. The upper bound assumes that the two profiles agree up to permutation.
A constant profile has no inequivalent rearrangement.
"""

import argparse
import json
from collections import defaultdict
from math import factorial, prod
from pathlib import Path


def extremal(counts):
    """Return the sharp order, minimum group order attaining it, and an example.

    In each column put one representative of every level still available.
    Generate the kernel of total sign in the product of the column groups
    by pairing one fixed transposition with each of the other generators.
    """
    counts = list(counts)
    if (
        not counts
        or any(type(c) is not int or c < 0 for c in counts)
        or not sum(counts)
    ):
        raise ValueError("expected nonnegative integer counts with positive sum")
    positions = defaultdict(list)
    for i, c in enumerate(counts):
        positions[c].append(i)
    if len(positions) == 1:
        raise ValueError("a constant profile has no distinct rearrangement")
    levels = sorted(positions, key=lambda c: (-len(positions[c]), c))
    columns = [[] for _ in positions[levels[0]]]
    for c in levels:
        for column, index in zip(columns, positions[c]):
            column.append(index)
    heights = [len(col) for col in columns]
    degree = sum(h * (h - 1) // 2 for h in heights)
    order = prod(factorial(h) for h in heights) // 2
    swaps = [(col[0], i) for col in columns for i in col[1:]]
    u, v = swaps[0]
    other = counts.copy()
    other[u], other[v] = other[v], other[u]
    generators = []
    for a, b in swaps[1:]:
        p = list(range(len(counts)))
        p[u], p[v] = p[v], p[u]
        p[a], p[b] = p[b], p[a]
        generators.append(p)
    return {
        "first_difference": degree,
        "minimum_group_order": order,
        "columns": columns,
        "action": {
            "degree": len(counts),
            "generators": generators,
            "left": counts,
            "right": other,
        },
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="+", type=int)
    parser.add_argument("--write-action", type=Path)
    args = parser.parse_args()
    try:
        result = extremal(args.counts)
        if args.write_action:
            args.write_action.write_text(
                json.dumps(result["action"], indent=2) + "\n", encoding="ascii"
            )
        print(json.dumps(result, indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
