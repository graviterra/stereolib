#!/usr/bin/env python3
"""Replay finite uniform-ring profiles, signed collisions, and realizable pendant examples."""

import sys
from itertools import product
from math import comb
from pathlib import Path

from check_branched_cycloalkane_stereo import build_graph
from check_halocycloalkane_priority import letters

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from heterocycle_ring_recovery import _pendant_key, assignments
from uniform_branch_profile import candidates, census, descriptors, normalized, profile


def tree(height):
    branch = 1
    for _ in range(height):
        branch = (branch, branch, 1)
    return branch


def strings(length):
    return map("".join, product("01", repeat=length))


def signed_images(word):
    back = "".join("0" if x == "1" else "1" for x in reversed(word))
    return {w[k:] + w[:k] for w in (word, back) for k in range(len(w))}


def actual(n, raw_pair, words, *, molecular=False):
    pair = tuple(sorted(raw_pair, key=_pendant_key, reverse=True))
    mask = profile(n, pair)
    assert profile(n, pair[::-1]) == mask and normalized(mask) in set(candidates(n))
    rows = 0
    for h in words:
        hand = [b == "1" for b in h]
        # Also check the opposite supplied pendant order: all hand bits must flip.
        if rows % 2:
            frame = [not b for b in hand]
            pairs = [pair[::-1]] * n
        else:
            frame = hand
            pairs = [pair] * n
        pred = descriptors(h, mask)
        full = "".join(v.descriptor or "." for v in assignments(pairs, frame))
        assert pred == full, (n, mask, h, pred, full)
        assert descriptors(h, normalized(mask)) == (
            pred if mask[0] == "0" else pred.translate(str.maketrans("rs", "sr"))
        )
        if molecular:
            mol = build_graph(pairs, frame)
            independent = "".join(label or "." for label in letters(mol, range(n)))
            assert independent == pred, (n, mask, h, independent, pred)
        rows += 1
    return rows


def finite():
    total = 0
    for n in range(3, 22):
        table = census(n)
        q = n // 2
        assert len(table) == 1 + (q - 1) + comb(q - 1, 2)
        unique = {mask for mask, pair in table.items() if pair is None}
        assert unique == (
            set(table) if n < 8 else {"0011", "0100"} if n == 9 else set()
        )
        for mask, pair in table.items():
            if pair:
                a, b = pair
                assert descriptors(a, mask) == descriptors(
                    b, mask
                ) and b not in signed_images(a)
            else:
                # Independently record every signed-orbit image of the first
                # hand seen with each full indexed label word.
                allowed = {}
                for h in strings(n):
                    key = descriptors(h, mask)
                    if key not in allowed:
                        allowed[key] = signed_images(h)
                    assert h in allowed[key]
        total += len(table)
    a, b = "001100110011", "010111101000"
    assert b not in signed_images(a)
    for mask in strings(6):
        assert descriptors(a, mask) == descriptors(b, mask)
    return total


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    masks = finite()
    assert profile(9, (1, tree(7))) == "0011"
    comparisons = actual(9, (tree(7), 1), strings(9))
    ternary = (1, 1, 1)
    for _ in range(6):
        ternary = (ternary,) * 3
    ternary_pair = (ternary, (ternary,) * 3)
    assert profile(9, ternary_pair) == "0100"
    comparisons += actual(9, ternary_pair, ("001010011", "110110100"))
    for size, pair in ((5, ((17,), 1)), (6, ((1, 1, 1), (9, 9, 9))), (4, (tree(4), 1))):
        comparisons += actual(size, pair, strings(size))
    assert profile(4, (tree(3), 1)) == "01"
    controls = actual(4, (tree(3), 1), strings(4), molecular=True)
    print(
        f"{masks} normalized profiles through C21; {comparisons + controls} "
        f"full-reader hand words, including {controls} independent RDKit controls. "
        "At C9 exactly 0011 and 0100 are injective; (B7,H) and (T7,T8) realize them."
    )


if __name__ == "__main__":
    main()
