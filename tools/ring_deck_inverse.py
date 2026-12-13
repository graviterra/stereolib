"""Invert mixtures of methylated rings by exact four-carbon shape counts.

The readings are expected counts per molecule of specified distance
matrices modulo permutations among methyl carbons. Subtracting the
same reference works with counts over all carbons. No atom numbers
are observed. See the companion note for the geometric identification.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

from flexible_six import require

TILES = ("01000010010000100100001001000010", "11110110111101000010111101000010")
PHASES = (0, 8, 14, 3)
EXAMPLES = {
    12: ("000001010011", "010111011110"),
    18: ("000100001000101101", "101001100101000000"),
    24: ("001011100110110100011001", "011011100101100100011010"),
}


EXTRA_24 = {
    "pooled": ("010001000010010000100010", "010001000010001001000010"),
    "mirror": ("010101000000100111111010", "010111111011000000101101"),
}


def signs(choices):
    """Most significant ternary digit first. The first choice in each pair is -1."""
    seq = (1, 1, -1, -1)
    for t in choices:
        require(t in (-1, 1), "sign required")
        seq = tuple(v * a for v in seq for a in (t, 1, -t))
    return seq


def chart(seq):
    return "".join(TILES[int(x == 1)] for x in seq) * 2


def states(bits):
    return tuple(int(b) ^ (i % 2) for i, b in enumerate(bits))


def offsets(q):
    return tuple(32 * i + p for i, p in zip(q, PHASES, strict=True))


def methyl_count(y, sites):
    """Count both orientations of the specified all-inner shape."""
    return sum(
        all(y[(i + e * j) % len(y)] == 0 for j in sites)
        for e in (1, -1)
        for i in range(len(y))
    )


def four_sum(seq, q):
    return sum(prod(seq[(i + j) % len(seq)] for j in q) for i in range(len(seq)))


def eligible(n):
    """Generate shifts of every informative tuple, possibly with repeats."""
    rng = Random(739)
    for _ in range(32 * n):
        a, b, c = sorted(rng.sample(range(1, n // 2), 3))
        if b <= n // 4:
            yield (0, a, b, c)
    for a, b in combinations(range(1, n // 4 + 1), 2):
        for c in range(b + 1, n // 2):
            yield (0, a, b, c)


def insert(basis, row):
    """Exact online elimination. Return true only for a new pivot."""
    row = list(map(Fraction, row))
    for i, entry in enumerate(row):
        if not entry:
            continue
        if i not in basis:
            basis[i] = [x / entry for x in row]
            return True
        for j, y in enumerate(basis[i]):
            row[j] -= entry * y
    return False


def design(k):
    require(type(k) is int and k >= 1, "positive number of choices required")
    seqs = [signs(t) for t in product((-1, 1), repeat=k)]
    n = len(seqs[0])
    ref = states(chart(seqs[0]))
    basis = {}
    insert(basis, [1] * len(seqs))
    rows = []
    for q in eligible(n):
        sums = [four_sum(x, q) for x in seqs]
        if not insert(basis, sums):
            continue
        sites = offsets(q)
        require(sites[2] * 20 <= 3 * len(ref), "large base")
        count = methyl_count(ref, sites)
        # Two periods, one forward phase, product coefficient +1/16.
        delta = [x - sums[0] for x in sums]
        require(all(d % 8 == 0 for d in delta), "nonintegral count")
        rows.append({"offsets": sites, "counts": [count + d // 8 for d in delta]})
        if len(basis) == len(seqs):
            break
    require(len(basis) == len(seqs), "insufficient observations")
    return {"marks": len(ref), "readings": rows}


def recover(plan, counts):
    """Recover the probability vector exactly. Counts may be rational strings."""
    rows = plan["readings"]
    n = len(rows) + 1
    require(type(counts) is list, "expected an array of counts")
    require(len(counts) == n - 1, "one expected count per reading")
    require(
        all(type(x) in (str, int, Fraction) for x in counts), "exact counts required"
    )
    basis = {}
    insert(basis, [1] * n + [1])
    for row, val in zip(rows, counts, strict=True):
        require(len(row["counts"]) == n, "wrong panel width")
        insert(basis, [*row["counts"], Fraction(val)])
    require(set(basis) == set(range(n)), "singular panel")
    x = [Fraction(0)] * n
    for i in reversed(range(n)):
        x[i] = basis[i][-1] - sum(x[j] * basis[i][j] for j in range(i + 1, n))
    require(all(a >= 0 for a in x), "outside the population simplex")
    return x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "k", type=int, help="number of choices (panel size grows exponentially)"
    )
    parser.add_argument(
        "--counts", type=Path, help="JSON array of exact expected counts"
    )
    args = parser.parse_args()
    plan = design(args.k)
    if args.counts:
        solution = recover(plan, json.loads(args.counts.read_text()))
        plan["probabilities"] = {
            format(i, f"0{args.k}b"): str(p) for i, p in enumerate(solution)
        }
    print(json.dumps(plan, indent=2))


if __name__ == "__main__":
    main()
