"""Exact finite bounds for three extra binary dimensions. See paired-length.tex.

The only search is over small integer rank profiles. Each branch bounds
all choices of an alternating map with that profile. Attainability is
not assumed. All comparisons, including cutoff tests, use integers.
"""

import json
from functools import cache
from math import comb

OPTIONS = sorted(
    ((a + b - 1, a, b) for b in range(1, 7) for a in range(1, b + 1)), reverse=True
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prepend(hist, a, b):
    """Counts of the rank lower bound after adding an earlier probe pair."""
    out = [0] * max(len(hist) + 1, b + 1)
    for k, count in enumerate(hist):
        out[k] += count
        out[max(k + 1, a)] += count
        out[max(k + 1, b)] += 2 * count
    return tuple(out)


def possible(hist, extra, target):
    """Can E[2^(-rank)] times (5/8)^extra still reach target/128?"""
    m = len(hist) - 1
    numerator = sum(count << (m - r) for r, count in enumerate(hist))
    return 128 * numerator * 5**extra >= target * (sum(hist) << m) * 8**extra


def rank_bound(delta):
    """Maximum relaxed cost with moment at least (2^delta+1)/128."""
    target = (1 << delta) + 1
    initial = (1,)
    require(not possible(initial, 9, target), "more than eight steps")
    best = 0
    winner = ()

    def visit(hist, score, path):
        nonlocal best, winner
        if score > best:
            best = score
            winner = path
        if len(path) == 8:
            return
        for gain, a, b in OPTIONS:
            new_score = score + gain
            # Even taking eleven per pair, at least this many further
            # pairs would be needed to beat the current upper envelope.
            extra = max(0, (best - new_score) // 11 + 1)
            if len(path) + 1 + extra > 8:
                continue
            new_hist = prepend(hist, a, b)
            if possible(new_hist, extra, target):
                visit(new_hist, new_score, ((a, b),) + path)

    visit(initial, 0, ())
    return best, winner


def power_bound(numerator, denominator, target, scale):
    """Largest exponent j with (numerator/denominator)^j >= target/scale."""
    j = 0
    while numerator ** (j + 1) * scale >= denominator ** (j + 1) * target:
        j += 1
    return j


@cache
def binomial_sum(m):
    return sum(comb(m, j) for j in range(8))


@cache
def active_bound(offset):
    """Largest A meeting the balanced binomial inequality."""
    a = 0
    while 2**a <= (1 << offset) * binomial_sum(a // 2) * binomial_sum((a + 1) // 2):
        a += 1
    return a - 1


def site_bound(delta, k, rank):
    target = (1 << delta) + 1
    scale = 128 << (delta - k)
    blocks = power_bound(11, 32, target, scale)
    overlap = power_bound(3, 4, target, scale)
    columns = rank + delta - k + blocks
    pairs = k * (7 + k) // 2
    maximum = max(
        (3 * active_bound(c + overlap) + 2 * pairs - c - 4 * (3 - delta)) // 2
        for c in range(columns + 1)
    )
    return {
        "k": k,
        "blocks": blocks,
        "overlap": overlap,
        "columns": columns,
        "active": active_bound(columns + overlap),
        "pairs": pairs,
        "sites": maximum,
    }


def census():
    results = []
    for delta in range(4):
        rank, path = rank_bound(delta)
        cases = [site_bound(delta, k, rank) for k in range(delta + 1)]
        results.append({"delta": delta, "rank": rank, "profile": path, "cases": cases})
    require([r["rank"] for r in results] == [43, 35, 26, 22], "rank table")
    sizes = [[c["sites"] for c in r["cases"]] for r in results]
    require(
        sizes == [[145], [141, 138], [135, 129, 129], [132, 130, 126, 126]],
        "length table",
    )
    return results


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
