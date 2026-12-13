"""Separate every pair of orbits on the 30-vertex cage by signed products.

This calculation enumerates orbit representatives and refines partitions.
It is independent of the Pfaffian shortcut and distance census in cage_hands.
Requires NumPy 2.0 or later. Site zero is the leftmost printed bit.
"""

import json
from collections import Counter
from itertools import combinations

import numpy as np
from cage_hands import HALF, _map_table, actions, apply, parts


def representatives():
    """Fix first part, minimize second in its stabilizer, then test swaps."""
    least = np.full(HALF + 1, 65535, dtype=np.uint16)
    words = np.arange(HALF + 1, dtype=np.uint16)
    blocks = []
    for x in range(HALF + 1):
        if least[x] < x:
            continue
        fixed = []
        extra = np.zeros(HALF + 1, dtype=np.int16)
        allowed = np.ones(HALF + 1, dtype=bool)
        for a, b in parts():
            ax = apply(a, x)
            least[ax] = x
            if ax == x:
                fixed.append(b)
            # An exchanging map can tie the first coordinate only here.
            y = sum(
                1 << i for i, j in enumerate(a) if bool(x >> (abs(j) - 1) & 1) ^ (j < 0)
            )
            bx = apply(b, x)
            if bx < y:
                allowed[y] = False
            if bx == y:
                extra[y] += 1
        candidates = words[(least >= x) & allowed]
        images = _map_table(fixed, candidates)
        keep = images.min(axis=1) == candidates
        sizes = (images == candidates[:, None]).sum(axis=1) + extra[candidates]
        if (1440 % sizes[keep]).any():
            raise ArithmeticError("invalid stabilizer")
        blocks.append((x, candidates[keep], sizes[keep]))
    full = np.concatenate([x + (ys.astype(np.uint32) << 15) for x, ys, _ in blocks])
    stabilizers = np.concatenate([s for _, _, s in blocks])
    if (1440 // stabilizers).sum() != 1 << 30:
        raise ArithmeticError("lost or duplicated a class")
    return full, stabilizers


def products(k):
    """One signed sum per surviving support orbit, zero for a sign conflict."""
    seen = set()
    group = list(actions())
    images = [[1 << (abs(i) - 1) for i in g] for g in group]
    negatives = [sum(1 << i for i, v in enumerate(g) if v < 0) for g in group]
    for slots in combinations(range(30), k):
        source = sum(1 << i for i in slots)
        if source in seen:
            continue
        terms = {}
        zero = False
        for bits, mask in zip(images, negatives, strict=True):
            target = sum(bits[i] for i in slots)
            s = 1 - 2 * ((mask & source).bit_count() % 2)
            if terms.setdefault(target, s) != s:
                zero = True
        seen.update(terms)
        yield source, {} if zero else terms


def evaluate(words, terms):
    """Signed Walsh sums. Absolute intermediate values are at most 1440."""
    masks = np.array(list(terms), dtype=np.uint32)
    weights = np.array(list(terms.values()), dtype=np.int16)
    if len(words) <= 30000:
        ans = []
        for i in range(0, len(words), 2048):
            parity = np.bitwise_count(words[i : i + 2048, None] & masks) & 1
            ans.append(weights.sum() - 2 * (parity @ weights).astype(np.int32))
        return np.concatenate(ans)
    xs, indices = np.unique(words & HALF, return_inverse=True)
    values = np.zeros((len(xs), HALF + 1), dtype=np.int16)
    signs = 1 - 2 * (np.bitwise_count(xs[:, None] & masks) & 1).astype(np.int16)
    np.add.at(values, (np.arange(len(xs))[:, None], masks >> 15), signs * weights)
    for i in range(15):
        block = values.reshape(-1, 2, 1 << i)
        tmp = block[:, 0, :].copy()
        block[:, 0, :] += block[:, 1, :]
        block[:, 1, :] = tmp - block[:, 1, :]
    return values[indices.ravel(), words >> 15]


def bits(x):
    return format(x, "030b")[::-1]


def refine():
    words, stab = representatives()
    first = np.zeros(len(words), dtype=np.int8)
    active = np.arange(len(words))
    labels = np.zeros(len(words), dtype=np.int64)
    steps = []
    last = []
    for k in range(1, 7):
        n = live = 0
        for support, terms in products(k):
            n += 1
            if not terms:
                continue
            live += 1
            if not len(active):
                continue
            vals = evaluate(words[active], terms).astype(np.int64)
            if k % 2:
                first[active[(vals != 0) & (first[active] == 0)]] = k
            _, labels, counts = np.unique(
                4096 * labels + vals, return_inverse=True, return_counts=True
            )
            labels = labels.ravel()
            keep = counts[labels] > 1
            active = active[keep]
            labels = labels[keep]
        _, counts = np.unique(labels, return_counts=True)
        steps.append(
            {
                "order": k,
                "support_orbits": n,
                "surviving": live,
                "cells": len(words) - len(active) + len(counts),
                "tied_classes": len(active),
                "tied_pairs": int((counts * (counts - 1)).sum() // 2),
                "largest": int(counts.max(initial=1)),
            }
        )
        if len(active) == 2:
            last = [int(x) for x in words[active]]
        if not len(active):
            break
    if len(active) or not last:
        raise ArithmeticError("expected one final pair, then discrete partition")
    # A class that becomes a singleton without an odd distinction must
    # coincide with its mirror: all even sums agree on a mirror pair.
    return {
        "steps": steps,
        "first_odd": {
            str(int(k)): {
                "classes": int((first == k).sum()),
                "labelled": int((1440 // stab[first == k]).sum()),
                "stabilizers": dict(
                    sorted(Counter(map(int, stab[first == k])).items())
                ),
            }
            for k in np.unique(first)
        },
        "last_pair": [bits(x) for x in last],
    }


def exceptional(x, y):
    """Bigraded test on the part-preserving group. No partition refinement."""
    from fractions import Fraction

    from odd_correlations import krawtchouk

    if x & HALF != y & HALF:
        raise ValueError("first parts must agree")

    def distances(u, v):
        return Counter(
            (
                ((u & HALF) ^ apply(a, v & HALF)).bit_count(),
                ((u >> 15) ^ apply(b, v >> 15)).bit_count(),
            )
            for a, b in parts()
        )

    own = distances(x, x)
    cross = distances(x, y)
    if own != distances(y, y) or own[0, 0] != 1 or cross[0, 0] != 0:
        raise ArithmeticError("unexpected distance profiles")
    if any(
        not any(apply(g, v) == v ^ ((1 << 30) - 1) for g in actions()) for v in (x, y)
    ):
        raise ArithmeticError("missing mirror map")

    # Own and cross distances coincide in the reverse direction by inversion.
    # Each full orbit is its oriented half-orbit together with its negative.
    def energy(i, j):
        return Fraction(
            sum(
                (own[a, b] - cross[a, b]) * krawtchouk(15, a, i) * krawtchouk(15, b, j)
                for a, b in own | cross
            ),
            360,
        )

    levels = [[energy(i, j) for j in range(16)] for i in range(16)]
    if any(v < 0 for line in levels for v in line):
        raise ArithmeticError("negative squared norm")
    completions = [
        sorted(
            {apply(b, z >> 15) for a, b in parts() if apply(a, x & HALF) == x & HALF}
        )
        for z in (x, y)
    ]
    cols = [[sum(v >> i & 1 for v in c) for i in range(15)] for c in completions]
    if cols[0] != cols[1] or not set(completions[0]).isdisjoint(completions[1]):
        raise ArithmeticError("unexpected conditional distributions")
    # Four pairs on a quadrilateral, two matchings sharing its diagonal.
    sites = [0, 1, 6, 9, 17, 23]
    mask = sum(1 << i for i in sites)

    def mean(z):
        return Fraction(
            sum(1 - 2 * ((apply(g, z) & mask).bit_count() % 2) for g in actions()), 1440
        )

    return {
        "minimum_distance": min(i + j for i, j in cross),
        "conditional_completions": [[bits(v)[:15] for v in c] for c in completions],
        "conditional_column_sums": cols[0],
        "distance_counts": [
            [i, j, own[i, j], cross[i, j]] for i, j in sorted(own | cross)
        ],
        "squared_differences_before_exchange": [
            [str(v) for v in row] for row in levels
        ],
        "full_order_six": str(sum(levels[i][6 - i] for i in range(7))),
        "zero_based_sites": sites,
        "means": [str(mean(v)) for v in (x, y)],
    }


def main():
    report = refine()
    report["certificate"] = exceptional(
        *(int(row[::-1], 2) for row in report["last_pair"])
    )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
