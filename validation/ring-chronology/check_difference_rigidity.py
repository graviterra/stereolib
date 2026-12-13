"""Finite obstruction test for the seven binary labels of the Fano plane."""

import json
import sys
from collections import Counter
from itertools import combinations, product
from math import gcd, lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import simplex
from check_sparse_closure import scalar, word


def normalized_lifts(masks):
    """Use vertex flips to make a spanning tree of incidences positive."""
    components = [1 << i for i in range(14)]
    free = []
    for i, row in enumerate(masks):
        for j in range(7):
            if row >> j & 1:
                a, b = components[i], components[7 + j]
                if a == b:
                    free.append((i, j))
                else:
                    components = [a | b if x in (a, b) else x for x in components]
    assert len(set(components)) == 1 and len(free) in (8, 15)
    for signs in range(1 << len(free)):
        neg = [0] * 7
        for h, (i, j) in enumerate(free):
            neg[i] |= ((signs >> h) & 1) << j
        yield neg


def realised(masks, neg, *, expected_rank=None):
    """All masks in the rational span, using fraction-free elimination."""
    width = max(masks).bit_length()
    rows = []
    cols = []
    for a, b in zip(masks, neg, strict=True):
        row = [((a >> j) & 1) - 2 * ((b >> j) & 1) for j in range(width)]
        for i, r in zip(cols, rows, strict=True):
            row = [r[i] * y - row[i] * x for x, y in zip(r, row, strict=True)]
        if not any(row):
            continue
        i = next(j for j, v in enumerate(row) if v)
        for j, r in enumerate(rows):
            new = [row[i] * x - r[i] * y for x, y in zip(r, row, strict=True)]
            rows[j] = [z // gcd(*new) for z in new]
        cols.append(i)
        rows.append([z // gcd(*row) for z in row])
    assert all(
        r[i] and all(not r[j] for j in cols if i != j)
        for r, i in zip(rows, cols, strict=True)
    )
    if expected_rank is not None:
        assert len(cols) == expected_rank
    # Every ternary vector is determined by its pivot entries.
    denom = lcm(*(r[i] for r, i in zip(rows, cols, strict=True)))
    columns = [
        [r[j] * (denom // r[i]) for r, i in zip(rows, cols, strict=True)]
        for j in range(width)
        if j not in cols
    ]
    result = set()
    for choice in product((-1, 0, 1), repeat=len(cols)):
        tail = [sum(c * x for c, x in zip(col, choice, strict=True)) for col in columns]
        if all(x in (-denom, 0, denom) for x in tail):
            jtail = iter(tail)
            by_col = dict(zip(cols, choice, strict=True))
            result.add(
                sum(
                    1 << j
                    for j in range(width)
                    if (by_col[j] if j in by_col else next(jtail))
                )
            )
    return result


def planes(masks, neg, triples):
    code = {0, *masks}
    spurious = set()
    for i, j, k in triples:
        a, b = masks[i], masks[j]
        # Exactly two signed entries occur per active coordinate.
        # The half-sum survives there iff their signs agree.
        base = (a | b) ^ neg[i] ^ neg[j] ^ neg[k]
        plane = {base, base ^ a, base ^ b, base ^ a ^ b}
        assert len(plane) == 4 and len(plane & code) in (0, 4)
        if base not in code:
            spurious.update(plane)
    return spurious


def append(masks, neg, columns):
    rows = list(masks)
    signs = list(neg)
    for col, b in columns:
        for j in range(7):
            rows[j] = (rows[j] << 1) | ((masks[j] >> col) & 1)
            signs[j] = (signs[j] << 1) | ((b >> j) & 1)
    return rows, signs


def duplicates(masks, neg, triples, extensions, doubled):
    # Normalize each appended column by making its first sign positive.
    possible = []
    for col in range(7):
        active = [j for j, mask in enumerate(masks) if mask >> col & 1]
        support = sum(1 << j for j in active)
        original = sum(((neg[j] >> col) & 1) << j for j in active)
        for choices in product((0, 1), repeat=3):
            b = sum(v << j for v, j in zip(choices, active[1:], strict=True))
            if b in (original, original ^ support):
                continue
            if len(planes(*append(masks, neg, [(col, b)]), triples)) == 6:
                possible.append((col, b))
    assert len(possible) == 4
    labels = sum(1 << col for col, _ in possible)
    assert labels in masks and len({col for col, _ in possible}) == 4
    doubled[labels] += 1
    for size in range(5):
        for subset in combinations(possible, size):
            rows, signs = append(masks, neg, subset)
            words = realised(rows, signs, expected_rank=4)
            assert {0, *rows} <= words
            extra = len(words) - 8
            assert (extra == 6) == (size == 4) and extra >= 6
            extensions[size, extra] += 1


def sharp_example():
    labels = (1, 2, 3, 4, 5, 6, 7, 2, 3, 6, 7)
    code = {
        sum(((u & x).bit_count() % 2) << i for i, x in enumerate(labels))
        for u in range(8)
    }
    masks = set()
    for a, b, c, d in product((-1, 0, 1), repeat=4):
        row = (a, b, c, d, -b + c + d, b - d, c + d, a - c, a - b, a - c - d, a - b + d)
        if max(map(abs, row)) <= 1:
            masks.add(sum((x != 0) << j for j, x in enumerate(row)))
    assert code <= masks and masks - code == {1921, 103, 842, 1196, 1330, 724}
    return {"target": sorted(code), "additional": sorted(masks - code)}


def run():
    masks = [
        sum(((u & j).bit_count() % 2) << (j - 1) for j in range(1, 8))
        for u in range(1, 8)
    ]
    code = {0, *masks}
    triples = [
        (i, j, k)
        for i, j, k in combinations(range(7), 3)
        if masks[i] ^ masks[j] ^ masks[k] == 0
    ]
    assert len(triples) == 7
    counts = Counter()
    refined = Counter()
    extensions = Counter()
    doubled = Counter()
    optima = []
    lines = [127 ^ c for c in masks]
    hamming = code | {127 ^ c for c in code}
    for neg in normalized_lifts(masks):
        spurious = planes(masks, neg, triples)
        if len(spurious) == 6:
            duplicates(masks, neg, triples, extensions, doubled)
        counts[len(spurious)] += 1
        if len(spurious) <= 8:
            words = realised(masks, neg)
            assert code | spurious <= words
            refined[len(words) - len(code)] += 1
            if len(words) == 15:
                assert words < hamming
                optima.append((hamming - words).pop())

    expected = {word(range(1, 8), 0, u) for u in range(8)}
    assert scalar({"coefficients": simplex(3)}) == expected
    assert sorted(optima) == sorted(lines)
    assert sum(counts.values()) == 32768 and sum(refined.values()) == 120
    assert min(refined) == 7 and min(counts) == 6 and counts[6] == 56
    assert doubled == dict.fromkeys(masks, 8)
    dual = Counter()
    for neg in normalized_lifts(lines):
        words = realised(lines, neg)
        assert hamming <= words
        dual[len(words) - len(hamming)] += 1
    assert sum(dual.values()) == 256 and min(dual) == 16
    # A real copy of the binary check matrix. Only the 3,5,6 line fails.
    coeffs = [1, 5, 6, 25, 26, 30, 31]
    supports = {
        sum((v != 0) << j for j, v in enumerate(xs))
        for xs in product((-1, 0, 1), repeat=7)
        if sum(a * x for a, x in zip(coeffs, xs, strict=True)) == 0
    }
    assert supports == hamming - {52}
    return {
        "eleven": sharp_example(),
        "extensions": [[*key, num] for key, num in sorted(extensions.items())],
        "doubled": dict(sorted(doubled.items())),
        "optimal_omissions": sorted(optima),
        "weights": coeffs,
        "choices": sum(counts.values()),
        "extra_by_union": dict(sorted(counts.items())),
        "small_unions": dict(sorted(refined.items())),
        "dual": dict(sorted(dual.items())),
        "full_arms": len(expected),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(run(), indent=2))
