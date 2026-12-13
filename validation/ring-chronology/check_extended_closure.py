"""Finite replays for the direct overall-parity extension construction.

The proof for all sizes is analytic. These checks independently count cuts,
test the two exceptional block sizes and recover the scalar sign tables
at four and eight sites. Larger lengths use explicit signing witnesses.
"""

import json
import sys
from collections import Counter
from functools import reduce
from itertools import combinations
from math import comb
from operator import xor
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from extended_ring_closure import (
    build,
    extended_column,
    hamming_extension,
    has_partition,
    internal_pairs,
    lift,
    recognize,
    reserve_size,
    sign_block,
    site,
)


def bound(u, w):
    q = u + w
    if q == 4:
        return (0, 0, 1, 2, 0)[u]
    return max(0, (w - q // 3) * comb(u, 2), u * w * ((q - 2) // 3) - u * comb(w, 2))


def verify_inequality():
    seen = 0
    for m in range(4, 36):
        for n in (m, m + 1):
            D = 2 if m == 4 else m // 2 + 1
            for a in range(m + 1):
                for b in range(n + 1):
                    if a + b < 2 or a + b > m or (a, b) in ((0, n), (m, 0)):
                        continue
                    x, y = m - a, n - b
                    count = (
                        bound(a, x) * y
                        + bound(x, a) * b
                        + bound(b, y) * x
                        + bound(y, b) * a
                    )
                    assert count >= D * (a + b), (m, n, a, b, count)
                    seen += 1
    assert seen == 16544
    return seen


def verify_internal():
    for q in range(4, 37):
        p = internal_pairs(q)
        c = Counter(p.values())
        assert len(p) == comb(q, 3)
        assert all(set(v) <= set(k) for k, v in p.items())
        assert all((q - 2) // 3 <= c[v] <= q // 3 for v in combinations(range(q), 2))
        if q == 4:
            for S in range(16):
                count = sum(
                    sum((S >> i) & 1 for i in v) == 1
                    and sum((S >> i) & 1 for i in k) == 2
                    for k, v in p.items()
                )
                assert count >= bound(S.bit_count(), 4 - S.bit_count())
    return 36


def mask(v):
    return sum(1 << i for i, _ in v)


def reserve(d):
    m = (d + 1) // 2
    return [
        sum(1 << i for i in support if i < d)
        for k in (2, 4)
        for support in combinations(range(d + 1), k)
        if sum(i < m for i in support) % 2
    ]


def verify_actual_cuts():
    checked = 0
    for d in range(7, 13):
        m, n = (d + 1) // 2, (d + 2) // 2
        D = 2 if m == 4 else m // 2 + 1
        cols = reserve(d)
        assert len(cols) == reserve_size(d)
        assert has_partition(cols, d)
        assert not has_partition(cols[:-1] + cols[:1], d)
        P = [tuple(map(mask, site(h, d))) for h in cols]
        for S in range(1, 1 << d):
            if S == (1 << m) - 1:
                continue
            C = sum((a & S).bit_count() == 1 and (b & S).bit_count() == 1 for a, b in P)
            size = min(S.bit_count(), d + 1 - S.bit_count())
            assert C >= D * size - (size == 1), (d, S, C)
            # At most D-2 selected crossing edges can be lost from
            # this internal supply if the partition needs correction.
            A = (1 << m) - 1
            I = sum((a & S).bit_count() == 1 for a, b in P[m * n :])
            r = min((A & S).bit_count(), m - (A & S).bit_count())
            s = min((S & ~A).bit_count(), n - (S & ~A).bit_count())
            assert I >= 2 * D * r + D * s + 2 * (D - 2)
            checked += 1
    return checked


def verify_word(d, cols, target, word):
    assert (
        reduce(xor, (h for h, c in zip(cols, word, strict=True) if c == "E"), 0)
        == target
    )
    pairs, coeffs = build(cols, d, target)
    if d >= 7:
        labels, shift = recognize(cols, d, target)
        assert has_partition(labels, d)
        assert all(
            mask(a) ^ mask(b) == h | ((h.bit_count() % 2) << d)
            for (a, b), h in zip(pairs, labels, strict=True)
        )
        assert reduce(xor, (mask(a) for a, b in pairs)) == shift | (
            (shift.bit_count() % 2) << d
        )
        base = len(cols) + 1
        scores = [base**i for i in range(d)] + [0]
        for (a, b), (u, v) in zip(pairs, coeffs, strict=True):
            for option, value in ((a, u + v), (b, u - v)):
                assert sum(t for i, t in option) == 0
                assert len({i for i, t in option}) == len(option)
                assert all(0 <= i <= d and abs(t) == 1 for i, t in option)
                assert 2 * sum(scores[i] * t for i, t in option) == value
    signs = lift(cols, d, word, target)
    assert all(
        a * b == (-1 if c == "E" else 1) and abs(a) == abs(b) == 1
        for c, (a, b) in zip(word, signs, strict=True)
    )
    assert not sum(a * s + b * t for (a, b), (s, t) in zip(coeffs, signs, strict=True))
    balances = [0] * (d + 1)
    for (s, _), pair, c in zip(signs, pairs, word, strict=True):
        for i, t in pair[c == "E"]:
            balances[i] += s * t
    assert not any(balances)
    return signs


def verify_sparse(d):
    # Choose every reserve edge internally. Force absolute first-block
    # imbalance two at p. Extra internal pairs restore the degree parities.
    m = (d + 1) // 2
    cols = reserve(d)
    choices = []
    for col in cols:
        a, b = site(col, d)
        choices.append(a if (mask(a) & ((1 << m) - 1)).bit_count() % 2 == 0 else b)
    triples = list(combinations(range(m), 3))
    if m == 4:
        triples = [triples[0], triples[2]]
    for t in triples[:2]:
        h = sum(1 << i for i in (*t, m, m + 1, m + 2))
        cols.append(h)
        choices.append(site(h, d)[0])
    odd = reduce(xor, map(mask, choices))
    for side in [range(m), range(m, d + 1)]:
        points = [i for i in side if (odd >> i) & 1]
        assert len(points) % 2 == 0
        for i, j in zip(points[::2], points[1::2], strict=True):
            h = (1 << i) | ((1 << j) if j < d else 0)
            cols.append(h)
            choices.append(next(x for x in site(h, d) if x))
    first = {j: v for j, v in enumerate(choices) if len(v) > 2}
    before, demand = sign_block(first, m + 1, 0)
    assert abs(demand[m]) == 2
    assert all((mask(v) & ((1 << m) - 1)).bit_count() != 1 for v in choices)
    pairs, _ = build(cols, d)
    word = "".join(
        "Z" if a == t else "E" for t, (a, b) in zip(choices, pairs, strict=True)
    )
    after = verify_word(d, cols, 0, word)
    assert sum(before[j] != after[j][0] for j in first) == 1


def verify_words():
    rng = Random(71)
    num = 0
    for d in range(3, 17):
        standard = hamming_extension(d - 1)
        assert standard == list(range(1 << (d - 1), 1 << d))
        if d >= 7:
            labels = [extended_column(h, d) for h in standard]
            assert recognize(standard, d) == (labels, 0)
            assert len(set(labels)) == len(labels)
            assert all(
                (h & ((1 << ((d + 1) // 2)) - 1)).bit_count() % 2 == 1 for h in labels
            )

        # An invertible shear followed by a cyclic shift. The overall
        # parity functional is no longer just the high bit.
        def transform(h, d=d):
            x = h ^ ((h << 1) & ((1 << d) - 1))
            return (x >> 1) | ((x & 1) << (d - 1))

        transformed = [transform(h) for h in standard] + [0, 0, transform(standard[-1])]
        cases = [standard, transformed]
        if d >= 7:
            cases.append(reserve(d) + [rng.randrange(1 << d) for _ in range(100)])
        for cols in cases:
            rng.shuffle(cols)
            word = "".join(rng.choice("ZE") for _ in cols)
            target = reduce(
                xor, (h for c, h in zip(word, cols, strict=True) if c == "E"), 0
            )
            verify_word(d, cols, target, word)
            num += 1
    return num


def verify_block_bounds():
    # Every subset of the five complements, and seven independent
    # columns at eight rows with one full column. Repetitions test
    # cancellation before the rounding step in all three cases.
    for q in (4, 5, 8):
        if q == 4:
            masks = [15]
        elif q == 5:
            masks = [31 ^ (1 << j) for j in range(5)]
        else:
            masks = [0xFF, 0x0F, 0x17, 0x27, 0x47, 0x1B, 0x1D]
        sums = {0}
        for h in masks:
            sums.update({x ^ h for x in sums})
        if q == 8:
            assert len(sums) == 128
        for subset in range(1 << len(masks)):
            block = {}
            for j, h in enumerate(masks):
                indices = [i for i in range(q) if h >> i & 1]
                vector = tuple((i, (-1) ** k) for k, i in enumerate(indices))
                for _ in range(2 + ((subset >> j) & 1)):
                    block[len(block)] = vector
            signs, demand = sign_block(block, q, 0)
            assert all(abs(signs[j]) == 1 for j in block)
            assert max(map(abs, demand)) <= (2 if q <= 5 else 4)
            for j, v in block.items():
                for i, t in v:
                    demand[i] += t * signs[j]
            assert not any(demand)
    return 2 + 32 + 128


def verify_syndromes():
    cols = hamming_extension(6)
    for syndrome in range(128):
        bits = set()
        if syndrome & 63:
            bits.add(syndrome & 63)
        if (len(bits) % 2) != (syndrome >> 6):
            bits.add(0)
        word = "".join("E" if j in bits else "Z" for j in range(64))
        verify_word(7, cols, syndrome, word)
    assert recognize(cols[:-1] + [1], 7) is None
    assert recognize(cols[:-1] + cols[:1], 7) is None
    for word in ("E" + "Z" * 63, "Z" * 63, "?" * 64):
        try:
            lift(cols, 7, word)
        except ValueError:
            continue
        raise AssertionError("accepted invalid word")
    return 128


def verify_sign_tables():
    for r in (2, 3):
        cols = hamming_extension(r)
        for syndrome in (0, 1, (1 << (r + 1)) - 1):
            _, coeffs = build(cols, r + 1, syndrome)
            for bits in range(1 << len(cols)):
                totals = {0}
                residual = syndrome
                for j, (h, (a, b)) in enumerate(zip(cols, coeffs, strict=True)):
                    if bits >> j & 1:
                        residual ^= h
                        b = -b
                    totals = {z + s * (a + b) for z in totals for s in (-1, 1)}
                assert (0 in totals) == (residual == 0)
    return 6


def verify():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for d in range(7, 17):
        verify_sparse(d)
    return {
        "forced_partition_corrections": 10,
        "cut_size_inequalities": verify_inequality(),
        "maximum_triple_assignment_order": verify_internal(),
        "nonpartition_cuts": verify_actual_cuts(),
        "sampled_signings": verify_words(),
        "all_64_site_syndromes": verify_syndromes(),
        "exceptional_block_signings": verify_block_bounds(),
        "complete_sign_tables": verify_sign_tables(),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
