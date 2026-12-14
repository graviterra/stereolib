"""Exact binary example and numerical checks of the rank-eight proof.

Coordinates are odd subsets of ten modulo complement. Omit index 9,
record the first eight bits, and restore bit 8 by odd parity. An even
byte splits {8,9}. On odd bytes the gauge is the largest occupied index.
This checks a witness, not the universal exclusion of real sign systems.
"""

import json
from collections import Counter
from itertools import combinations

INPUTS = range(256)
FULL = 1023
PAIRS = tuple((1 << i) | (1 << j) for i, j in combinations(range(10), 2))
ANCHORS = tuple(1 << i for i in range(8)) + (0, 255)


def key(mask: int) -> int:
    """Odd subset or even direction, using the representative omitting bit 9."""
    return (mask ^ FULL if mask & 512 else mask) & 255


def color(x: int) -> int:
    return x.bit_length() - 1 if x.bit_count() % 2 else 0


def normalized(x: int) -> int:
    """Undo the affine subtraction in RC5 to make all ten anchors zero."""
    value = color(x)
    for j in range(8):
        if x >> j & 1:
            value ^= j
    return value


GAUGES = tuple(map(normalized, INPUTS))


def lift(x: int) -> int:
    """Exterior bits, one splitting bit, eight one-hot maximum bits."""
    return x | (1 << (9 + color(x)) if x.bit_count() % 2 else 256)


def insert(basis: dict[int, int], word: int) -> None:
    while word:
        bit = word.bit_length()
        if bit not in basis:
            basis[bit] = word
            break
        word ^= basis[bit]


def formal_check() -> dict:
    """Compare the proposed lift with all formal pair relations independently."""
    projected = [x | (color(x) << 8) for x in INPUTS]
    binary = {}
    proposed = {}
    relations = {}
    first = {}
    for x in INPUTS:
        insert(binary, projected[x] | 2048)
        insert(proposed, lift(x))
        for y in range(x):
            delta = projected[x] ^ projected[y]
            value = lift(x) ^ lift(y)
            pair = (1 << x) | (1 << y)
            initial, reference = first.setdefault(delta, (pair, value))
            if value != reference:
                raise AssertionError("A pair sum does not lift")
            insert(relations, pair ^ initial)

    if (len(binary), len(proposed), 256 - len(relations)) != (12, 16, 16):
        raise AssertionError("Unexpected augmented ranks")
    # Breadth-first enumeration with one unit of cost per row. The low
    # byte, splitting bit, and parity of each maximum determine a lift.
    lengths = {0: 0}
    frontier = {0}
    rows = [lift(x) for x in INPUTS]
    while frontier:
        following = {word ^ v for word in frontier for v in rows} - lengths.keys()
        depth = lengths[next(iter(frontier))] + 1
        lengths.update(dict.fromkeys(following, depth))
        frontier = following
    if len(lengths) != 1 << len(proposed):
        raise AssertionError("Incomplete lifted space")
    profile = Counter()
    for word, length in lengths.items():
        if word & 255 or length % 2:
            continue
        gauge = 0
        for j in range(8):
            if word & (1 << (9 + j)):
                gauge ^= j
        if not gauge:
            profile[length] += 1
    target = 0
    for x in ANCHORS:
        target ^= lift(x)
    if profile != {0: 1, 6: 14, 10: 1} or lengths[target] != 10:
        raise AssertionError("Unexpected minimum lengths")
    return {
        "distinct_nonzero_pair_sums": len(first),
        "affine_rank_with_constant": len(binary),
        "formal_lift_rank": 256 - len(relations),
        "minima": dict(sorted(profile.items())),
    }


def witnesses(p: int) -> list[int]:
    """Choose one member of p as origin. Test every even exterior word."""
    i = p & -p
    result = []
    for x in range(1024):
        if x & p or x.bit_count() % 2 or not 0 < x < (FULL ^ p ^ x):
            continue
        if GAUGES[key(i ^ x)] == GAUGES[key(i ^ p ^ x)]:
            result.append(x)
    return result


def collision_check() -> dict:
    """Measure witnesses, both adjacency energies and the two-center count."""
    if any(GAUGES[x] for x in ANCHORS):
        raise AssertionError("Anchor gauges must vanish before comparing pairs")
    swaps = {p: witnesses(p) for p in PAIRS}
    ranks = Counter()
    saturated = []
    for p in PAIRS:
        i = p & -p
        outside = [1 << j for j in range(10) if not (1 << j) & p]
        # Only earlier positions, up to complement, can take part.
        predicted = {
            min(x, FULL ^ p ^ x) for x in range(1, i) if x.bit_count() % 2 == 0
        }
        predicted.discard(0)  # The full exterior set is the empty class.
        if set(swaps[p]) != predicted:
            raise AssertionError("Unexpected ordered witness family")
        basis = {}
        for x in swaps[p]:
            insert(basis, x)
        # Chosen representatives omit the highest exterior bit.
        ranks[len(basis)] += 1
        incoming = sum(
            (x & p).bit_count() == 1 for q in PAIRS if not (p & q) for x in swaps[q]
        )
        original = transformed = collisions = 0
        for x in range(1024):
            if x & p:
                continue
            a, b = key(x ^ i), key(x ^ i ^ p)
            if x.bit_count() % 2 == 0:
                original += 2 * (GAUGES[a] != GAUGES[b])
                continue
            m = Counter(GAUGES[a ^ key(u)] for u in outside)
            n = Counter(GAUGES[b ^ key(u)] for u in outside)
            collisions += sum(v * (v - 1) // 2 for v in m.values())
            transformed += sum((m[j] - n[j]) ** 2 for j in range(8))
        if collisions != 2 * incoming or original != 4 * (63 - len(swaps[p])):
            raise AssertionError("Incorrect counts")
        if not 4 * original <= transformed <= 8 * collisions:
            raise AssertionError("Energy inequality violated")
        if not incoming:
            if len(swaps[p]) != 63:
                raise AssertionError("Missing exterior witness")
            saturated.append([j for j in range(10) if (1 << j) & p])
    if [8, 9] not in saturated or sum(ranks.values()) != 45:
        raise AssertionError("Expected a saturated pair")
    return {"witness_ranks": dict(sorted(ranks.items())), "saturated_pairs": saturated}


if __name__ == "__main__":
    print(json.dumps({"binary": formal_check(), "cube": collision_check()}, indent=2))
