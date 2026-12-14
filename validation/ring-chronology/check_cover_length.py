"""Exact length bounds from coset leaders. See mixed-cover.tex.

Use the product-rank recursion via check_product_length. Each bound is
uniform in the code, so no search over molecular drawings is involved.
"""

import json
from fractions import Fraction
from functools import cache
from math import comb

from check_product_length import census as rank_census
from check_product_length import require


@cache
def moment(length, radius=7):
    """Upper bound for the mean of 4^(-weight) at the given radius."""
    counts = [comb(length, i) for i in range(radius + 1)]
    weighted = sum(Fraction(n, 4**i) for i, n in enumerate(counts))
    return Fraction(5, 8) ** length * sum(counts) / weighted


def active_residual(threshold):
    """Test every length split. A geometric majorant certifies the tail."""
    size = 0
    feasible = None
    while 4**14 * Fraction(5, 8) ** size >= threshold**2:
        for a in range(size // 2 + 1):
            b = size - a
            if moment(a) * moment(b) >= threshold**2:
                feasible = (a, b)
        size += 1
    require(feasible is not None, "empty length range")
    return feasible, size


def bounds(delta, prior, blocks):
    k = prior["k"]
    p = Fraction(2**delta + 1, 128 << (delta - k))
    # Each orthogonal block independently spends a factor of at most 11/32.
    effective = p * Fraction(32, 11) ** blocks
    (a, b), stop = active_residual(effective)
    c = prior["columns"] - prior["blocks"] + blocks
    inactive = k * (k + 7) // 2
    active = c + a + b
    paired = (3 * active + 2 * inactive - c - 4 * (3 - delta)) // 2
    forest = active + inactive - (3 - delta)
    return {
        "delta": delta,
        "k": k,
        "p": str(p),
        "blocks": blocks,
        "effective": str(effective),
        "c": c,
        "inactive": inactive,
        "split": [a, b],
        "residual": a + b,
        "cutoff": stop,
        "pair_suppression": paired,
        "tree_redrawing": forest,
    }


def census():
    results = [
        bounds(row["delta"], case, b)
        for row in rank_census()
        for case in row["cases"]
        for b in range(case["blocks"] + 1)
    ]
    maxima = [r for r in results if not r["blocks"]]
    lookup = {(r["delta"], r["k"]): r for r in maxima}
    for result in results:
        baseline = lookup[result["delta"], result["k"]]
        for kind in ("pair_suppression", "tree_redrawing"):
            require(result[kind] <= baseline[kind], "block maximum")
    require(
        [r["pair_suppression"] for r in maxima]
        == [115, 111, 110, 107, 105, 103, 107, 104, 102, 103],
        "suppression count",
    )
    require(
        [r["tree_redrawing"] for r in maxima]
        == [92, 87, 87, 81, 81, 81, 80, 79, 79, 81],
        "forest count",
    )
    return results


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
