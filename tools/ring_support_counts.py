#!/usr/bin/env python3
"""Recover counts from the complete Boolean table of exact E supports.

Read a JSON list of 2^n booleans on stdin. Bit i of a list index selects E
at site i (zero-based). An unset bit means Z. The output gives two lists
in the same order. "signings" counts vectors in {0, ±1}^n with exactly the
specified support. "lifts" includes two shoulder choices at each Z site.

The input must come from a single homogeneous real linear system on these
signed variables. The checks are necessary but insufficient to establish
that a given support table comes from such a system.
"""

from __future__ import annotations

import argparse
import json
import sys
from math import isqrt


def _transform(values: list[int], direction: int) -> None:
    """In-place subset zeta transform (+1) or Möbius inversion (-1)."""
    stride = 1
    while stride < len(values):
        for start in range(stride, len(values), 2 * stride):
            for j in range(start, start + stride):
                values[j] += direction * values[j - stride]
        stride *= 2


def recover(feasible: list[bool]) -> list[int]:
    """Compute signing counts in O(n² 2^n) arithmetic and O(n 2^n) integers."""
    if not isinstance(feasible, list) or not all(type(bit) is bool for bit in feasible):
        raise ValueError("expected a JSON list of booleans")
    size = len(feasible)
    if not size or size & (size - 1):
        raise ValueError("the number of entries must be a positive power of two")
    if not feasible[0]:
        raise ValueError("empty support must be feasible")

    n = size.bit_length() - 1
    counts = [1] + [0] * (size - 1)
    layers: list[list[int]] = [[]]  # Rank zero is excluded from both factors.
    for k in range(1, n + 1):
        cross = [0] * size
        for i in range(1, k // 2 + 1):
            left, right = layers[i], layers[k - i]
            factor = 1 if 2 * i == k else 2
            for mask in range(size):
                cross[mask] += factor * left[mask] * right[mask]
        # Retain unions equal to the mask. At rank k the two parts must
        # then be disjoint because their sizes already sum to k.
        _transform(cross, -1)
        layer = [0] * size
        for mask in range(size):
            if mask.bit_count() != k:
                continue
            if feasible[mask]:
                square = 1 + cross[mask]
                root = isqrt(square)
                if root * root != square:
                    raise ValueError(f"mask {mask} would need a nonintegral count")
                counts[mask] = layer[mask] = 1 + root
            elif cross[mask]:
                raise ValueError(f"mask {mask} is a union of disjoint feasible parts")
        if k < n:
            _transform(layer, 1)
            layers.append(layer)
    return counts


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        counts = recover(json.load(sys.stdin))
    except (ValueError, RecursionError) as exc:
        parser.error(str(exc))
    n = len(counts).bit_length() - 1
    lifts = [c << (n - a.bit_count()) for a, c in enumerate(counts)]
    print(json.dumps({"signings": counts, "lifts": lifts}))


if __name__ == "__main__":
    main()
