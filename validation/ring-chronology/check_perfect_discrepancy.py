"""Exact finite part of the discrepancy bounds and the perfect-code examples.

Maximize over every possible half-integral mean, including biased trials.
No parity assumption on the row support is used.
"""

import json
from fractions import Fraction
from functools import cache
from math import comb


@cache
def maximum(r, bound):
    """Recurrence adds trials with exactly r non-deterministic parameters."""
    if not r:
        return Fraction(), ()
    best, where = maximum(r - 1, bound)
    denominator = (2 * r) ** r
    for a in range(1, 2 * r):
        numerator = sum(
            comb(r, j) * a**j * (2 * r - a) ** (r - j)
            for j in range(r + 1)
            if abs(2 * j - a) > bound
        )
        p = Fraction(numerator, denominator)
        if p > best:
            best, where = p, ((r, a),)
        elif p == best and p:
            where += ((r, a),)
    return best, where


def core(length):
    if length == 23:
        g = sum(1 << j for j in (0, 1, 5, 6, 7, 9, 11))
        words = [0]
        for j in range(12):
            words += [x ^ (g << j) for x in words]
    elif length == 3:
        words = list(range(8))
    else:
        masks = [
            sum((j >> i & 1) << (j - 1) for j in range(1, length + 1))
            for i in range(length.bit_length())
        ]
        words = [
            x
            for x in range(1 << length)
            if all((x & mask).bit_count() % 2 == 0 for mask in masks)
        ]
    return set(words)


def verify_core(m, r, t, bound):
    assert r - 2 * t == bound + 1
    p, params = maximum(r, bound)
    assert m * p == 1 and params == ((r, r),), (m, p, params)
    words = core(r)
    ones = (1 << r) - 1
    assert len(words) == 2 * m and all((x ^ ones) in words for x in words)
    # Every constructed code is linear by construction. Minimum weight and
    # sphere volume prove the packing and covering conditions simultaneously.
    volume = sum(comb(r, j) for j in range(t + 1))
    assert min(x.bit_count() for x in words if x) == 2 * t + 1
    assert len(words) * volume == 1 << r
    reps = [x for x in words if not x & 1]
    # Orthogonal real columns certify rank. For the m=4,8 examples,
    # row sign changes to even-weight representatives also give zero sums.
    cols = [sum((x >> i & 1) << j for j, x in enumerate(reps)) for i in range(r)]
    assert all(
        2 * (u ^ v).bit_count() == m for i, u in enumerate(cols) for v in cols[:i]
    )
    if m in (4, 8):
        even = [x for x in words if x.bit_count() % 2 == 0]
        assert len(even) == m and all(
            sum(x >> i & 1 for x in even) * 2 == m for i in range(r)
        )
    return {
        "rows": m,
        "rank": r,
        "radius": t,
        "ball_volume": volume,
        "maximum_failure_probability": str(p),
        "unique_maximizer": params[0],
        "discrepancy": bound + 1,
    }


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    ratios = {}
    for m in range(2, 64):
        p, _ = maximum(m - 1, (m + 1) // 2)
        ratios[m] = m * p
        if m not in (4, 8):
            assert m * p < 1
    assert max((q, m) for m, q in ratios.items() if q < 1) == (Fraction(618, 625), 6)
    assert 2 * 64 < 2**8  # exp(8) > 2^8, and 2m exp(-m/8) decreases thereafter
    certificates = [
        verify_core(*case)
        for case in ((4, 3, 0, 2), (8, 7, 1, 4), (1024, 15, 1, 12), (2048, 23, 3, 16))
    ]
    p, params = maximum(31, 28)
    assert (1 << 25) * p > 1
    print(
        json.dumps(
            {
                "row_bound_times_m": {m: str(q) for m, q in ratios.items()},
                "sharp_cases": certificates,
                "limit_of_test": {
                    "rows": 1 << 25,
                    "rank": 31,
                    "threshold": 28,
                    "maximizers": params,
                    "union_bound": str(p * (1 << 25)),
                },
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
