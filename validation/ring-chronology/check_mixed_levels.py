"""Independent group shifts with two varying magnitudes. Exact integer checks.

Requires NumPy and check_quadratic_chart.py from the manuscript companion.
The only NumPy products involve bounded integer arrays, never floating point.
"""

import json
from collections import Counter
from fractions import Fraction
from itertools import chain, combinations, combinations_with_replacement, product
from math import gcd

import numpy as np
from check_quadratic_chart import F, broaden, parts, require, triples

WALSH = np.array(F, dtype=np.int64)
X = np.arange(16, dtype=np.int64)
DIRECTIONS = sorted(
    {tuple(sorted((a, b, a ^ b))) for a, b in combinations(range(1, 16), 2)}
)
PLANES = np.array(
    [
        [[x, x ^ a, x ^ b, x ^ c] for x in range(16) if min(x ^ a, x ^ b, x ^ c) > x]
        for a, b, c in DIRECTIONS
    ]
)
SIGN_BITS = np.zeros((2048, 16), dtype=np.int64)
SIGN_BITS[:, [i for i in range(16) if i not in (0, 1, 2, 4, 8)]] = (
    np.arange(2048)[:, None] >> np.arange(11)
) & 1
SIGN_PLANE = np.bitwise_xor.reduce(SIGN_BITS[:, PLANES], axis=3) == 0
MARK = 1024  # encodes a formal parameter, larger than any constant difference


def parameters(slopes, offsets):
    """Require each expression p*r + q to be one of the targets ±(r+d)."""
    values = None
    for p, q in slopes:
        if abs(p) == 1 and q in offsets:
            continue
        allowed = {Fraction(d - q, p - t) for t in (-1, 1) for d in offsets if p != t}
        values = allowed if values is None else values & allowed
    return values


def parallel_test(pattern, offsets):
    m = len(offsets)
    p = [1 if x < m else -1 for x in pattern]
    q = [s * offsets[x % m] for x, s in zip(pattern, p)]
    return parameters(
        [(sum(p) // 2 - i, sum(q) // 2 - j) for i, j in zip(p, q)], offsets
    )


def signed_patterns(offsets):
    """Yield fits for the rank-two changes forced by the initial level planes."""
    m = len(offsets)
    qtab = [parallel_test(t, offsets) for t in product(range(2 * m), repeat=4)]
    bad = {Fraction(-x - y, 2) for x in offsets for y in offsets} | {0}
    params = sorted(set.union(*(s for s in qtab if s is not None)) - bad)
    require(len(params) < 62, "parameter index range")
    generic = 1 << len(params)
    full = 2 * generic - 1
    lookup = np.array(
        [
            full if s is None else sum(1 << i for i, r in enumerate(params) if r in s)
            for s in qtab
        ],
        dtype=np.int64,
    )
    radix = (2 * m) ** np.arange(3, -1, -1)
    sign_code = m * (SIGN_BITS[:, PLANES] @ radix)
    binary = ((a, 65535 ^ a, 0) for a, _ in parts())
    partitions = binary if m == 2 else chain(binary, triples())
    for a, b, _ in partitions:
        colors = (a >> X) & 1
        if m == 3:
            colors += 2 * ((b >> X) & 1)
        even = np.bitwise_xor.reduce(colors[PLANES], axis=2) == 0
        forced = (SIGN_PLANE & even).any(axis=2)
        for shift in range(1 if m == 2 else 3):
            labels = (colors + shift) % m
            code = labels[PLANES] @ radix
            ok = np.bitwise_and.reduce(lookup[sign_code + code], axis=2)
            allowed = np.bitwise_and.reduce(np.where(forced, ok, full), axis=1)
            for i in np.flatnonzero(allowed):
                val = int(allowed[i])
                signs = 1 - 2 * SIGN_BITS[i]
                u = signs @ WALSH
                v = (signs * np.take(offsets, labels)) @ WALSH
                choices = (
                    None
                    if val == full
                    else [r for k, r in enumerate(params) if val >> k & 1]
                )
                yield u, v, choices


def insert(base, w):
    while w:
        k = w.bit_length()
        if k not in base:
            base[k] = w
            return
        w ^= base[k]


def all_sums(values):
    result = np.zeros(1, dtype=np.int64)
    for w in values:
        result = np.concatenate((result + w, result - w))
    return result


def obstruction(keep):
    """Return a mask forced by linear closure but missing from keep, or None."""
    base = {}
    for w in np.flatnonzero(keep):
        insert(base, int(w))
    if int(keep.sum()) == (1 << len(base)):
        return None
    span = [0]
    for v in base.values():
        span += [x ^ v for x in span]
    return next(i for i in span if not keep[i])


def exceptional(u, v, offsets):
    """Either restrict the parameter or certify a formal subfamily."""
    for i, j in combinations(range(16), 2):
        if (u[i], v[i]) == (0, 0) or (u[i], v[i]) not in ((u[j], v[j]), (-u[j], -v[j])):
            continue
        a, b = u.copy(), v.copy()
        a[[i, j]] *= -1
        b[[i, j]] *= -1
        for x, y in zip(a @ WALSH, b @ WALSH):
            if abs(x) != 16 or int(y) not in (16 * d for d in offsets):
                return {
                    Fraction(16 * d - int(y), int(x) - 16 * s)
                    for d in offsets
                    for s in (-1, 1)
                    if x != 16 * s
                }
    use = (u != 0) | (v != 0)
    a = all_sums(u[use])
    b = all_sums(v[use])
    require(max(abs(b)) + 32 < MARK, "formal encoding")
    ok = (abs(a) == 16) & np.isin(b, [16 * d for d in offsets])
    i = obstruction(ok)
    if i is None:
        return None
    return {
        Fraction(16 * d - int(b[i]), int(a[i]) - 16 * s)
        for d in offsets
        for s in (-1, 1)
        if a[i] != 16 * s
    }


def signatures(offsets, counts):
    target = 4 + len(offsets)
    for u, v, candidates in signed_patterns(offsets):
        counts["initial"] += 1
        if np.count_nonzero(abs(u) + abs(v)) <= target:
            continue
        if candidates is None:
            candidates = exceptional(u, v, offsets)
        formal = candidates is None
        for r in [Fraction(MARK)] if formal else candidates:
            k, den = int(r.numerator), int(r.denominator)
            if abs(k) > 1024 or den > 256:
                raise ValueError("integer bounds")
            z = k * u + den * v
            targets = {16 * abs(k + den * d) for d in offsets}
            if (
                0 in targets
                or len(targets) != len(offsets)
                or np.count_nonzero(z) <= target
            ):
                continue
            if not formal and not {abs(s) for s in broaden(z)} <= targets:
                continue
            raw = tuple(sorted(abs(int(x)) for x in z if x))
            sums = abs(all_sums(z[z != 0]))
            if obstruction(np.isin(sums, list(targets))) is not None:
                require(not formal, "lost formal code")
                continue
            actual = targets & set(map(int, sums))
            if not formal and actual != targets:
                continue
            counts["formal" if formal else "specific"] += 1
            g = gcd(*raw)
            yield tuple(x // g for x in raw), tuple(sorted(x // g for x in actual))


def check_ranks(fibers, m):
    rational, binary = {}, {}
    for rows in fibers:
        x = rows[0]
        for y in rows[1:]:
            insert(binary, x ^ y)
            w = [((x >> i) & 1) - ((y >> i) & 1) for i in range(m)]
            for j, v in rational.items():
                if w[j]:
                    w = [v[j] * b - w[j] * a for a, b in zip(v, w)]
                    g = gcd(*w)
                    if g:
                        w = [b // g for b in w]
            for j, t in enumerate(w):
                if t:
                    rational[j] = w
                    break
    require(len(rational) == len(binary), "within-level rank difference")


def classes(rows, m):
    columns = {sum(((x >> i) & 1) << j for j, x in enumerate(rows)) for i in range(m)}
    return {min(v, 63 - v) for v in columns}


def check_unavoidable(values, levels, target):
    m = len(values)
    sums = all_sums(values)
    fibers = [list(map(int, np.flatnonzero(sums == a))) for a in levels]
    require(all(fibers), "empty level")
    check_ranks(fibers, m)
    pairs = {}
    for i, j in combinations_with_replacement(range(len(levels)), 2):
        a, b = fibers[i], fibers[j]
        keys, inds = np.unique(np.bitwise_xor.outer(a, b), return_index=True)
        pairs[i, j] = {
            int(t): (a[k // len(b)], b[k % len(b)]) for t, k in zip(keys, inds)
        }
    for seq in combinations_with_replacement(range(len(levels)), 6):
        for parity in (0, (1 << m) - 1):
            compulsory = set(range(32))
            possible = False
            for order in ((0, 1, 2, 3, 4, 5), (0, 2, 1, 4, 3, 5), (0, 3, 1, 5, 2, 4)):
                a, b, c = [pairs[seq[order[i]], seq[order[i + 1]]] for i in (0, 2, 4)]
                for x, first in a.items():
                    for y, second in b.items():
                        last = c.get(x ^ y ^ parity)
                        if last is None:
                            continue
                        possible = True
                        rows = [0] * 6
                        for i, row in zip(order, first + second + last):
                            rows[i] = row
                        compulsory &= classes(rows, m)
                        if len(compulsory) <= target:
                            break
                    if len(compulsory) <= target:
                        break
                if not possible or len(compulsory) <= target:
                    break
            require(
                not possible or len(compulsory) <= target,
                ("too many compulsory labels", values, levels, seq, parity),
            )


def check():
    expected = (
        {"initial": 610, "specific": 90, "formal": 60, "signatures": 4},
        {"initial": 12697, "specific": 1237, "formal": 180, "signatures": 28},
    )
    reports = []
    for offsets, target in zip(((-1, 1), (-2, 0, 2)), expected, strict=True):
        counts = Counter()
        cases = sorted(set(signatures(offsets, counts)))
        counts["signatures"] = len(cases)
        require(counts == target, "level totals")
        reports.append({"offsets": offsets, "counts": counts, "signatures": cases})
        for a, b in cases:
            check_unavoidable(a, b, 4 + len(offsets))
    print(json.dumps(reports, sort_keys=True, indent=2))


if __name__ == "__main__":
    check()
