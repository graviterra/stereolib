"""Minimize the largest assembly for a small set of indexed E/Z words.

Example: python3 tools/stereo_assembly.py ZZZ EEZ EZE ZEE

Each consecutive pair of flanks reports E when the two bits differ, Z otherwise.
A flank is [key, states]. Each integer key independently selects a state index,
shared by all flanks with that key. A null key indicates a fixed bit. The result
matches the set of words, without imposing frequencies or identifying rotations.
The search is exhaustive and can be exponential even for short words.
"""

import argparse
import json
from functools import reduce
from itertools import combinations
from operator import or_


def _factorize(target, cap):
    """Find a sum of change sets, with each site used by at most two factors."""
    changes = sorted(target - {0})
    candidates = [
        (reduce(or_, subset), (0, *subset))
        for size in range(1, cap)
        for subset in combinations(changes, size)
    ]

    def search(start, sums, used, full):
        if sums == target:
            return []
        # Order is immaterial, and repeated factors are unnecessary. For any
        # nonzero a in A, A+A = A+(A minus a): swap summands if necessary,
        # replacing a+a by 0+0. Drop a singleton zero factor altogether.
        for i in range(start, len(candidates)):
            mask, factor = candidates[i]
            if mask & full:
                continue
            enlarged = {x ^ y for x in sums for y in factor}
            # Every factor contains 0, so extra words can never be removed.
            # If sums+A = sums then sums+A+B = sums+B for any continuation B.
            if enlarged == sums or not enlarged <= target:
                continue
            tail = search(i + 1, enlarged, used | mask, full | (used & mask))
            if tail is not None:
                return [factor, *tail]
        return None

    return search(0, {0}, 0, 0)


def solve(words):
    """Return two (key, states) tuples per site, minimizing maximum arity.

    Fix a setting realizing one reference word. Varying just one assembly
    gives a set of XOR changes containing 0, each in the translated target.
    Combine both flanks of a site first if they share a key. Independence
    means all XOR sums occur, and each site changes under at most two keys.
    Conversely, each factor touching a site takes one flank there. Complement
    the first flank at every reference E to restore the translation.
    """
    if isinstance(words, (str, bytes)):
        raise TypeError("supply a collection of E/Z words")
    try:
        words = list(words)
    except TypeError as exc:
        raise TypeError("supply a collection of E/Z words") from exc
    if not words or any(not isinstance(w, str) or not w or set(w) - set("EZ") for w in words):
        raise ValueError("expected one or more nonempty E/Z words")
    width = len(words[0])
    if any(len(w) != width for w in words):
        raise ValueError("all words must have the same length")

    masks = {sum(1 << i for i, c in enumerate(w) if c == "E") for w in words}
    reference = min(masks)
    target = {m ^ reference for m in masks}
    for cap in range(2, len(target)):
        factors = _factorize(target, cap)
        if factors is not None:
            break
    else:
        # One assembly can always enumerate the entire target.
        factors = [tuple(sorted(target))] if len(target) > 1 else []

    flanks = []
    for i in range(width):
        pair = []
        for key, factor in enumerate(factors):
            bits = tuple((x >> i) & 1 for x in factor)
            if any(bits):
                pair.append((key, bits))
        pair.extend([(None, (0,))] * (2 - len(pair)))
        if reference & (1 << i):
            key, bits = pair[0]
            pair[0] = (key, tuple(1 - b for b in bits))
        flanks.extend(pair)
    return flanks


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("words", nargs="+", help="equal-length strings over E and Z")
    args = parser.parse_args()
    try:
        flanks = solve(args.words)
    except (ValueError, TypeError) as exc:
        parser.error(str(exc))
    print(json.dumps({"arity": max(len(states) for _, states in flanks), "flanks": flanks}))


if __name__ == "__main__":
    main()
