"""Enumerate local phase masks under the contact kernel tests.

Bits of a pattern index the listed labels. A link mask represents the
linear form parity(mask & pattern) on the even patterns. Use the unique
representative with final bit zero. Lists describe one label at a time,
not globally realizable signings. Scalar magnitudes use units of c/2.
"""

import argparse
import json
from collections import Counter
from itertools import combinations_with_replacement, product


def dot(x: int, y: int) -> int:
    return (x & y).bit_count() % 2


def charge(labels: tuple[int, ...], pattern: int) -> int:
    result = 0
    for j, label in enumerate(labels):
        if pattern >> j & 1:
            result ^= label
    return result


def compatible(masks, variable, neutral, good):
    """Check forced magnitudes. Unknown values stay free."""
    fixed = {(j, 0): 0 for j in variable}
    rows = []
    for subset in range(1, 1 << len(masks)):
        members = [j for j in range(len(masks)) if subset >> j & 1]
        delta = 0
        for j in members:
            delta ^= masks[j]
        if any(dot(delta, p) for p in neutral):
            continue
        for p in good:
            if dot(delta, p):
                continue
            hits = [
                (j, dot(masks[j], p))
                for j in members
                if j not in variable or dot(masks[j], p)
            ]
            if len(hits) > 2:
                return False
            if hits:
                value = 2 if len(hits) == 1 else 1
                for key in hits:
                    if fixed.setdefault(key, value) != value:
                        return False
    for j in range(len(masks)):
        if (j, 0) in fixed and (j, 1) in fixed:
            x, y = fixed[j, 0], fixed[j, 1]
            if x == y:
                return False
            # Endpoint magnitudes in units of c/4, possibly equal within one link.
            pair = {x + y, abs(x - y)}
            if any(previous & pair for previous in rows):
                return False
            rows.append(pair)
    return True


def census(labels: tuple[int, ...], excluded: set[int], focus: int):
    k = len(labels)
    limit = 1 << (k - 1)
    phases = [p for p in range(2 * limit) if p.bit_count() % 2 == 0]
    neutral = [p for p in phases if charge(labels, p) == 0]
    good = {p for p in phases if charge(labels, p) not in excluded}
    target = (1 << focus) if focus < k - 1 else limit - 1
    found = []
    for size in range(1, 4):
        for initial in combinations_with_replacement(range(1, limit), size - 1):
            last = target
            for mask in initial:
                last ^= mask
            if not last or (initial and last < initial[-1]):
                continue
            masks = initial + (last,)
            # Bounds on the coarse responses from the two label theorems.
            supported = {
                j
                for j, mask in enumerate(masks)
                if not any(dot(mask, p) for p in neutral)
            }
            if k == 6 and len(supported) > 1:
                continue
            if k == 5 and (len(supported) > 2 or (size == 3 and len(supported) != 2)):
                continue
            for flags in product((0, 1), repeat=size):
                pairs = tuple(zip(masks, flags, strict=True))
                if pairs != tuple(sorted(pairs)):
                    continue
                variable = {j for j in range(size) if flags[j]}
                if not variable <= supported:
                    continue
                if compatible(masks, variable, neutral, good):
                    found.append(pairs)
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--list", action="store_true", help="include masks and variable flags"
    )
    args = parser.parse_args()
    result = []
    # Only the affine shape matters. The tests never use which point is root.
    for labels, excluded, focus in (
        ((0, 1, 2, 3, 4), {0, 1, 2, 3}, 0),
        ((0, 1, 2, 3, 4), {0, 1, 2, 3}, 4),
        ((0, 1, 2, 3, 4, 5), {0, 1}, 0),
    ):
        found = census(labels, excluded, focus)
        report = {
            "labels": labels,
            "focus": focus,
            "counts": dict(Counter(map(len, found))),
        }
        if args.list:
            report["masks_and_variable_flags"] = found
        result.append(report)
    print(json.dumps(result, indent=None if args.list else 2))


if __name__ == "__main__":
    main()
