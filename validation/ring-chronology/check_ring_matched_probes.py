"""Probe placement for the two matched 64-sign tables in rankseven, Section 10.

Numbers are zero-based. A row is an integer with a one for each negative sign.
Each extra probe compares one hidden position with observed position zero.
The output lists words and signs in the order in which positions are given.
"""

import json
from collections import Counter
from itertools import combinations, product

from check_ring_eight_cubic import CENTRAL, SLOTS, real_signs, xor_span

INPUTS = (0, 16, 32, 48, 8)
COPIES = (15, 31, 47, 63, 14)
PAIRS = tuple(zip(INPUTS, COPIES[1:] + COPIES[:1], strict=True))
HIDDEN = tuple(sorted(set(range(64)) - set(INPUTS + COPIES)))
ALL = (1 << 64) - 1


def copied(row: int) -> int:
    for source, target in zip(INPUTS, COPIES, strict=True):
        row = (row & ~(1 << target)) | (((row >> source) & 1) << target)
    return row


def majority_rows() -> set[int]:
    rows = set()
    for x in product((0, 1), repeat=5):
        bits = [x[0]] * 64
        for i, value in zip(INPUTS, x, strict=True):
            bits[i] = value
        for j in range(2, 5):
            count = x[0] + x[1] + x[j]
            bits[2*j-3], bits[2*j-2] = int(count >= 2), count % 2
            if 3 - 2*count != 2*(1-2*bits[2*j-3]) + 1-2*bits[2*j-2]:
                raise AssertionError("output signs violate the majority equation")
        rows.add(copied(sum(xi << i for i, xi in enumerate(bits))))
    return rows


def pinned(rows: set[int]) -> dict[str, int]:
    if len(rows) != 32 or {row ^ ALL for row in rows} != rows:
        raise AssertionError("expected sixteen opposite pairs")
    result = {}
    for row in rows:
        if copied(row) != row:
            raise AssertionError("repeated coordinates must agree")
        if not row & 1:
            word = "".join(str(((row >> i) ^ (row >> j)) & 1) for i, j in PAIRS)
            result[word] = row
    if len(result) != 16 or any(word.count("1") % 2 for word in result):
        raise AssertionError("expected every even pattern exactly once")
    return result


def verify() -> dict:
    basis = tuple(copied(x) for x in SLOTS + CENTRAL)
    cubic = real_signs(basis)
    majority = majority_rows()
    for table in (cubic, majority):
        generators = []
        span = {0}
        for row in sorted(table):
            if row not in span:
                generators.append(row)
                span |= {x ^ row for x in span}
        if len(generators) != 8 or len(set(xor_span(tuple(generators)))) != 256:
            raise AssertionError("incorrect binary dimension")
    a, b = pinned(cubic), pinned(majority)
    differences = []
    examples = []
    for word in sorted(a):
        delta = a[word] ^ b[word]
        if any((delta >> i) & 1 for i in INPUTS + COPIES):
            raise AssertionError("the measured signs differ")
        if bool(delta) != ("1" in word):
            raise AssertionError("only the unlit pattern should coincide")
        if delta:
            differences.append(delta)
        examples.append({"pattern": word, "cubic": f"{a[word]:016x}",
                         "majority": f"{b[word]:016x}", "differences": delta.bit_count()})

    # Bit k records whether this extra position distinguishes nonzero pattern k.
    coverage = {j: sum(((d >> j) & 1) << k for k, d in enumerate(differences))
                for j in HIDDEN}
    statistics = []
    for size in (1, 2, 3):
        counts = Counter()
        best, example = -1, ()
        for positions in combinations(HIDDEN, size):
            mask = 0
            for j in positions:
                mask |= coverage[j]
            score = mask.bit_count()
            counts[score] += 1
            if score > best:
                best, example = score, positions
        statistics.append({"size": size, "tested": sum(counts.values()),
                           "best": best, "example": example, "scores": dict(sorted(counts.items()))})
    if not statistics[1]["best"] < 15 == statistics[2]["best"]:
        raise AssertionError("expected a minimum of three fixed positions")
    return {"observed_pairs": PAIRS, "reference": 0, "rows": examples, "fixed": statistics}


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
