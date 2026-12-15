"""Finite checks of the collision bounds for equal triple products.

The universal inequalities use the proofs in triples-energy.tex.
Here the rational arithmetic, distance multiplicities and small sign
tables can be checked without generating a real equation system.
"""

import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def bound(s):
    # s is the number of blocks failing (T2a). For s=6 we use n=0 only.
    one = 0 if s == 6 else F(5 * s, 8)
    pair = comb(s, 2) * (F(27, 16) if s == 2 else F(5, 8) if s == 6 else F(14, 16))
    three = comb(s, 3) * (F(27, 16) if s == 3 else F(27, 32))
    if s in (3, 4, 5):
        three += comb(s, 3) * F(2, 64)
    four = comb(s, 4) * (F(81, 32) if s == 4 else F(81, 64) + F(5, 128))
    five = comb(s, 5) * (F(243, 64) if s == 5 else F(243, 128))
    six = comb(s, 6) * F(729, 128)
    return 1 + one + pair + three + four + five + six


def estimates():
    records = {}
    for s in range(2, 7):
        value = bound(s)
        require(value < 2**s, (s, value))
        records[s] = {"upper": str(value), "required": 2**s, "n_zero_only": s == 6}
    return records


def tetrahedra():
    checked = outside = 0
    seen = set()
    for p, q, r in combinations(range(1, 21), 3):
        scores = sorted([p + q + r, p - q - r, q - p - r, r - p - q])
        edges = tuple(sorted(y - x for x, y in combinations(scores, 2)))
        require(edges not in seen, (p, q, r, edges))
        seen.add(edges)
        require(scores[3] - scores[2] != scores[1] - scores[0], scores)
        if not any(
            2 * w in (a + b, b - a)
            for a, b in combinations((p, q, r), 2)
            for w in (p, q, r)
        ):
            require(len(set(edges)) == 6, (p, q, r, edges))
            outside += 1
        checked += 1
    return {"checked": checked, "outside_condition": outside}


def ten_blocks():
    # Ordinary uncompressed energy for (v-1,v,v+1), v = 100^i.
    scores = Counter({0: 1})
    for i in range(1, 11):
        v = 100**i
        updated = Counter()
        for a, count in scores.items():
            for b in (3 * v, -v - 2, -v, -v + 2):
                updated[a + b] += count
        scores = updated
    pairs = sum(n * n for n in scores.values())
    require(len(scores) == 11 * 2**10 and sum(scores.values()) == 4**10, len(scores))
    require(pairs > 8**10, pairs)
    return {"scores": len(scores), "pairs": pairs, "threshold": 8**10}


def atoms():
    sizes = {}
    for n in range(2, 7):
        tested = 0
        for vals in combinations_with_replacement(range(1, 9), n):
            hist = Counter(
                sum(x * y for x, y in zip(row, vals, strict=True))
                for row in product((-1, 1), repeat=n)
            )
            if len(set(vals)) > 1:
                require(4 * max(hist.values()) <= 2**n, (vals, hist))
            if n == 4 and len(set(vals)) == 4:
                require(max(hist.values()) <= 2, (vals, hist))
            tested += 1
        sizes[n] = tested
    return sizes


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "energy": estimates(),
                "tetrahedra": tetrahedra(),
                "sign_sums": atoms(),
                "uncompressed": ten_blocks(),
            },
            indent=2,
            sort_keys=True,
        )
    )
