"""Verify the binary-rank contrast for the exceptional four-face-empty tens.

Use the first canonical ten at each prime in the supplied summary.json.
On every five-subset enumerate the entire local kernel modulo 2p, including
both pure parts. Every smaller support lies in at least one such subset.
"""

import json
import sys
from functools import cache
from itertools import combinations, permutations
from math import prod
from pathlib import Path

BINARY = {
    19: (0, 1, 2, 4, 7, 6, 8, 14, 12, 10),
    31: (0, 1, 2, 4, 7, 6, 8, 14, 16, 22),
}
INDICES = range(10)
FOUR = range(4)
SIGNS = tuple(
    ((-1) ** sum(row[i] > row[j] for i, j in combinations(FOUR, 2)), row)
    for row in permutations(FOUR)
)


def require(condition, witness):
    if not condition:
        raise AssertionError(witness)


@cache
def determinant(matrix):
    return sum(sign * prod(matrix[i][order[i]] for i in FOUR) for sign, order in SIGNS)


def dependencies(p, extra):
    sites = tuple(tuple(int(i == j) for j in FOUR) for i in FOUR)
    sites += tuple((*v, (1 - sum(v)) % p) for v in extra)
    require(len(set(sites)) == len(sites) == 10, p)
    result = {}
    for group in combinations(INDICES, 5):
        rows = tuple(sites[j] for j in group)
        a = tuple(
            (-1) ** i * determinant(rows[:i] + rows[i + 1 :]) % p for i in range(5)
        )
        require(any(a), (p, group))
        for j in FOUR:
            require(sum(a[i] * rows[i][j] for i in range(5)) % p == 0, (p, group))
        result[group] = a
    return result


def binary_kernel(labels, group):
    for mask in range(32):
        if mask.bit_count() % 2:
            continue
        b = tuple((mask >> j) & 1 for j in range(5))
        value = 0
        for i, j in enumerate(group):
            if b[i]:
                value ^= labels[j]
        if value == 0:
            yield b


def counts(p, a, b, r):
    # The two summands range independently over the p- and 2-parts.
    return tuple((2 * r * x + p * y) % (2 * p) for x, y in zip(a, b, strict=True))


def lower(p, rows):
    labels = BINARY[p]
    bits = 4 if p == 19 else 5
    require(len(set(labels)) == len(labels) == 10 and max(labels) < 2**bits, labels)
    require({0, *(1 << i for i in range(bits))} <= set(labels), labels)
    tested = 0
    for group, a in rows.items():
        for b in binary_kernel(labels, group):
            for r in range(p):
                word = counts(p, a, b, r)
                require(sum(word) != 2 * p, (p, group, a, b, word))
                tested += 1
    return {
        "labels": labels,
        "modulus": 2 * p,
        "binary_rank": 9 - bits,
        "five_subsets": len(rows),
        "residue_words": tested,
    }


def upper(rows):
    # Necessary compatibility of an arbitrary binary four-circuit with
    # the p-part. Use all six supersets and all p multiples in each.
    compatible = []
    tested = 0
    for support in combinations(INDICES, 4):
        possible = True
        for fifth in INDICES:
            if fifth in support:
                continue
            group = tuple(sorted((*support, fifth)))
            b = tuple(int(i != fifth) for i in group)
            for r in range(31):
                if sum(counts(31, rows[group], b, r)) == 62:
                    possible = False
                tested += 1
        if possible:
            compatible.append(support)
    pairs = {
        tuple(i for i in support if i not in (1, 4))
        for support in compatible
        if 1 in support
    }
    require(len(compatible) == 24, compatible)
    require(pairs == {(0, 5), (2, 3), (6, 7), (8, 9)}, pairs)
    require(all((0, 2, 6, i) not in compatible for i in (8, 9)), compatible)
    return {
        "residue_words": tested,
        "compatible_supports": compatible,
        "pairs_through_1_and_4": sorted(pairs),
    }


def main(path):
    data = json.loads(Path(path).read_text())["ten_orbits"]
    results = {}
    for p, expected in ((19, 27), (31, 1)):
        cases = data[str(p)]["canonical_extra_points"]
        require(len(cases) == expected, p)
        rows = dependencies(p, cases[0])
        results[p] = lower(p, rows)
        if p == 31:
            results[p]["upper_bound"] = upper(rows)
    return results


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_ring_mixed_tens.py summary.json")
    print(json.dumps(main(sys.argv[1]), indent=2, sort_keys=True))
