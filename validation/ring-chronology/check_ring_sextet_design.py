"""Incidence, projection and quarter-sum controls on six sign rows.

The 20-column example is an abstract sextet. No paired realization
hypothesis is made about this control.
"""

import json
from collections import Counter
from itertools import combinations

# Suppress the last bit (choose it zero up to complementation).
EVEN = [v for v in range(32) if v.bit_count() % 2 == 0]
ODD = [v for v in range(32) if v.bit_count() % 2 == 1]


def quarter_sum(e, v):
    score = 6 - 2 * (e ^ v).bit_count()
    if score % 4:
        raise ArithmeticError("Nonintegral quarter sum")
    return score // 4


def require(test):
    if not test:
        raise AssertionError("Sextet identity failed")


def main():
    blocks = [{v for v in EVEN if quarter_sum(e, v)} for e in ODD]
    dual = [{e for e in ODD if quarter_sum(e, v)} for v in EVEN]
    for family in (blocks, dual):
        require(len(family) == 16 and all(len(b) == 6 for b in family))
        require(all(len(b & c) == 2 for b, c in combinations(family, 2)))

    # Differences of the support masks are row differences up to complement.
    rows = {sum((v >> i & 1) << k for k, v in enumerate(EVEN)) for i in range(6)}
    differences = {x ^ y for x, y in combinations(rows, 2)} | {0}
    full = (1 << 16) - 1
    require(len(differences) == 16)
    require({x ^ y for x in differences for y in differences} == differences)
    supports = [sum((v in b) << k for k, v in enumerate(EVEN)) for b in blocks]

    # Last row is zero, as is the first bit of each row (column v=0).
    def pin(x):
        return x ^ full if x & 1 else x

    require({pin(x ^ supports[0]) for x in supports} == differences)

    # For any multiplicity vector the sixteen supports have the same
    # parity if the number of columns and each row weight are even.
    counts = Counter()
    for x in range(1 << 16):
        if x.bit_count() % 2 or any((x & r).bit_count() % 2 for r in rows):
            continue
        bits = {(x & b).bit_count() % 2 for b in supports}
        require(len(bits) == 1)
        if bits == {1}:
            counts[x.bit_count()] += 1

    example = EVEN + [0, 3, 5, 6]
    require(all(sum(v >> i & 1 for v in example) % 2 == 0 for i in range(6)))
    vectors = [[quarter_sum(e, v) for v in example] for e in ODD]
    require(all(sum(z) % 2 and max(map(abs, z)) == 1 for z in vectors))
    weights = [sum(map(abs, z)) for z in vectors]
    require(min(weights) == 7 and min(counts) == 4)
    print(
        json.dumps(
            {
                "even_columns": EVEN,
                "odd_multipliers": ODD,
                "classes_hit": [sorted(b) for b in blocks],
                "multiplicity_parities_by_weight": dict(sorted(counts.items())),
                "abstract_control": {
                    "columns": example,
                    "vectors": vectors,
                    "weights": weights,
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
