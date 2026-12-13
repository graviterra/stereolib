"""Exhaustive small binary tables, signed ring constructions and a large cut."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import (
    GRAY,
    compile_affine,
    edge_coefficients,
    for_json,
    null_basis,
    padded,
    short_checks,
    simplex,
)
from contact_codes import basis, bits, solve, span, sparse_basis, transpose


def check_lift(model):
    """Read a certificate by pair projections alone, independent of closure()."""
    k = model["arity"]
    offset = model["offset"]
    rows = model["lifts"]
    length = k * len(offset)

    def decode(t):
        return "".join(
            str(int(b) ^ (t[k * j : k * (j + 1)].count("1") % 2))
            for j, b in enumerate(offset)
        )

    assert all(len(x) == length for x in rows)
    assert list(map(decode, rows)) == model["words"]
    columns = list(zip(*rows, strict=True))
    unique = sorted(set(columns))
    tests = {
        (i, j): set(zip(x, y, strict=True))
        for i, x in enumerate(unique)
        for j, y in enumerate(unique)
        if i <= j
    }
    actual = set()
    for values in product("01", repeat=len(unique)):
        if all(
            (values[i], values[j]) in possible for (i, j), possible in tests.items()
        ):
            actual.add(decode("".join(values[unique.index(c)] for c in columns)))
    assert actual == set(model["words"])


def nonlinear():
    counts = Counter()
    for mask in range(1, 256):
        words = [bits(i, 3) for i in range(8) if mask >> i & 1]
        answer = solve({"words": words})
        check_lift(answer)
        closed = all(
            "".join(sorted(v)[1] for v in zip(*triple, strict=True)) in words
            for triple in combinations(words, 3)
        )
        assert answer["arity"] == (0 if len(words) == 1 else 1 if closed else 2)
        counts[answer["arity"], answer["affine_lower_bound"]] += 1
    assert counts == {(0, 0): 8, (1, 1): 157, (2, 1): 80, (2, 2): 10}
    for side in (True, False):
        large = ["0" * 33] + [
            ("1" + bits(1 << i, 32)) if side else (bits(1 << i, 32) + "1")
            for i in range(32)
        ]
        model = solve({"words": large})
        assert model["arity"] == 2
        assert all(
            "".join(
                str(int(a) ^ int(b)) for a, b in zip(row[::2], row[1::2], strict=True)
            )
            == word
            for word, row in zip(model["words"], model["lifts"], strict=True)
        )
    for bad in [
        None,
        [],
        {},
        {"words": []},
        {"words": ["a"]},
        {"words": ["1", "1"]},
        {"words": ["11", "0"]},
    ]:
        try:
            solve(bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    assert solve({"words": ["0" * 998 + w for w in ("00", "10", "11")]})["arity"] == 1
    assert (
        solve({"words": ["0" * 32] + [bits(1 << i, 32) for i in range(32)]})["arity"]
        == 1
    )
    return {f"arity_{k}_lower_{lower}": v for (k, lower), v in sorted(counts.items())}


def signed_support(coeffs):
    result = Counter()
    for pairs in product(((1, 1), (1, -1), (-1, 1), (-1, -1)), repeat=len(coeffs)):
        if not sum(a * r + b * l for (a, b), (r, l) in zip(coeffs, pairs, strict=True)):
            result[sum((r != l) << i for i, (r, l) in enumerate(pairs))] += 1
    return result


def test_compiler(rows, n, offset):
    result = compile_affine(
        {"offset": bits(offset, n), "generators": [bits(x, n) for x in rows]}
    )
    assert result["forced_Z"] == 0
    pairs = result["edges"]

    def edge(pair):
        return (1 << pair[0]) ^ (1 << pair[1])

    columns = [edge(a) ^ edge(b) for a, b in pairs]
    initial = 0
    for i, pair in enumerate(pairs):
        initial ^= edge(pair[offset >> i & 1])
    assert initial == 0 and basis(transpose(columns, n - len(rows) + 1)) == basis(
        null_basis(rows, n)
    )
    if n <= 4:
        assert set(signed_support(result["coefficients"])) == {
            offset ^ x for x in span(rows)
        }
        packed = padded(null_basis(rows, n), n, offset)
        assert signed_support(packed) == {offset ^ x: 2 for x in span(rows)}


def rref(n):
    for r in range(n + 1):
        for pivots in combinations(range(n), r):
            free = [
                (i, j)
                for i, p in enumerate(pivots)
                for j in range(p)
                if j not in pivots
            ]
            for k in range(1 << len(free)):
                rows = [1 << p for p in pivots]
                for l, (i, j) in enumerate(free):
                    if k >> l & 1:
                        rows[i] |= 1 << j
                yield rows


def census():
    counts = {}
    fails = Counter()
    for n in range(1, 8):
        histogram = Counter()
        for rows in rref(n):
            k, chosen = sparse_basis(rows)
            assert basis(chosen) == basis(rows)
            assert max(v.bit_count() for v in transpose(chosen, n)) == k
            histogram[k] += 1
            if k >= 3:
                assert n == 7 and k == 3
                plane = rows if len(rows) == 3 else null_basis(rows, n)
                assert set(transpose(plane, n)) == set(range(1, 8))
                fails[len(rows)] += 1
            if n >= 2:
                test_compiler(rows, n, ((1 << n) - 1) // 3)
        counts[n] = dict(sorted(histogram.items()))
    assert fails == {3: 30, 4: 30}
    assert [sum(row.values()) for row in counts.values()] == [
        2,
        5,
        16,
        67,
        374,
        2825,
        29212,
    ]
    return {"by_width_and_arity": counts, "obstructions_by_rank": dict(fails)}


def larger_checks():
    assert sorted(GRAY) == list(range(16))
    moves = [x ^ y for x, y in zip(GRAY, GRAY[1:] + GRAY[:1], strict=True)]
    assert Counter(moves) == {1: 4, 2: 4, 4: 4, 8: 4}
    assert (
        1
        - 16 * F(7, 63)
        + comb(16, 2) * F(42, 63 * 62)
        - comb(16, 3) * F(210, 63 * 62 * 60)
        > 0
    )
    rng = Random(312)
    for d, n in ((5, 30), (6, 16), (7, 11), (50, 54)):
        for _ in range(25):
            generators = [(1 << j) | rng.randrange(1 << d) for j in range(d, n)]
            test_compiler(generators, n, rng.randrange(1 << n))
    # All nonzero five-bit check columns require weight five in every basis.
    gens = null_basis(transpose(range(1, 32), 5), 31)
    assert short_checks(null_basis(gens, 31), 31) is None
    fallback = compile_affine(
        {"offset": "1" * 31, "generators": [bits(x, 31) for x in gens]}
    )
    assert fallback["method"] == "binary-half-sums"
    raw = [(1 << 16384, -7)]
    assert (
        tuple(int(x, 0) for x in for_json({"coefficients": raw})["coefficients"][0])
        == raw[0]
    )
    return fallback["forced_Z"]


def check_simplex():
    result = {}
    for r in (2, 3, 4, 5, 6):
        n = (1 << r) - 1
        eq = simplex(r)
        expected = {
            sum(((v & j).bit_count() % 2) << (j - 1) for j in range(1, n + 1))
            for v in range(n + 1)
        }
        if r <= 3:
            assert signed_support(eq) == {x: 2 for x in expected}
        if r >= 4:
            for i in range(n + 1):
                assert not sum(
                    (-1 if j == i else 1) * (a + (-1) ** ((i & j).bit_count() % 2) * b)
                    for j, (a, b) in enumerate(eq, 1)
                )
        if r == 4:
            # Independent meet in the middle on the scalar equation,
            # enumerating all 2^30 assignments via matches at a 15:15 cut.
            half = [x for pair in eq for x in pair]

            def sums(part):
                return Counter(
                    sum(x * y for x, y in zip(part, signs, strict=True))
                    for signs in product((-1, 1), repeat=len(part))
                )

            left, right = sums(half[:n]), sums(half[n:])
            assert sum(k * right[-v] for v, k in left.items()) == 32
        result[r] = {
            "sites": n,
            "words": len(expected),
            "max_bits": max(abs(x).bit_length() for pair in eq for x in pair),
        }
    return result


def regular(out):
    """Three partitions into sixes. One reproducible draw."""
    rng = Random(591)
    n = 114
    columns = [0] * n
    for layer in range(3):
        order = list(range(n))
        if layer:
            rng.shuffle(order)
        for j, v in enumerate(order):
            columns[v] |= 1 << (19 * layer + j // 6)
    checks = transpose(columns, 57)
    assert {v.bit_count() for v in checks} == {6}
    assert len(basis(columns)) == 55
    assert len(set(columns)) == n
    assert len({x ^ y for x, y in combinations(columns, 2)}) == comb(n, 2)
    assert len({x ^ y ^ z for x, y, z in combinations(columns, 3)}) == comb(n, 3)
    eight = [0, 2, 12, 17, 37, 38, 57, 59]
    assert all(sum((v >> i) & 1 for i in eight) % 2 == 0 for v in checks)
    cut = [
        2,
        4,
        7,
        10,
        12,
        15,
        17,
        20,
        21,
        23,
        25,
        31,
        33,
        34,
        36,
        37,
        38,
        39,
        45,
        47,
        49,
        50,
        51,
        52,
        53,
        54,
        56,
        57,
        58,
        63,
        65,
        66,
        69,
        72,
        73,
        74,
        78,
        81,
        82,
        83,
        86,
        87,
        88,
        89,
        90,
        91,
        92,
        94,
        96,
        99,
        100,
        104,
        105,
        107,
        110,
        111,
        113,
    ]
    assert len(set(cut)) == 57
    assert (
        len(basis(columns[i] for i in cut))
        == len(basis(v for j, v in enumerate(columns) if j not in cut))
        == 55
    )
    pairs = []
    for v in columns:
        a, b, c = [i for i in range(57) if v >> i & 1]
        pairs.append(((a, b), (c, 57)))
    coefs = edge_coefficients(pairs, [7**i for i in range(57)] + [0])
    # Check 59 generator words and the minimum-weight example by orienting
    # the selected graph along closed trails. Zero-based indexing.
    gens = null_basis(checks, n)
    for w in [0, *gens, sum(1 << i for i in eight)]:
        edges = [p[(w >> i) & 1] for i, p in enumerate(pairs)]
        adj = [set() for _ in range(58)]
        for i, (a, b) in enumerate(edges):
            adj[a].add(i)
            adj[b].add(i)
        assert all(len(v) % 2 == 0 for v in adj)
        total = 0
        for start in range(58):
            u = start
            while adj[u]:
                i = min(adj[u])
                a, b = edges[i]
                v = a ^ b ^ u
                adj[v].remove(i)
                adj[u].remove(i)
                x, y = coefs[i]
                total += (1 if u == a else -1) * (x + (-1 if w >> i & 1 else 1) * y)
                u = v
            assert u == start
        assert total == 0
    report = {
        "sites": n,
        "dimension": len(gens),
        "minimum_distance": 8,
        "arity_at_least": (8 * len(gens) + n - 1) // n,
        "partial_sums_at_least": 1 << 55,
        "coefficient_at_least": ((1 << 55) - 1 + 113) // 114,
    }
    if out:
        data = {
            **report,
            "checks": [bits(v, n) for v in checks],
            "cut": cut,
            "weight_eight": eight,
            "choices": pairs,
            "coefficients": coefs,
        }
        (out / "regular-114.json").write_text(json.dumps(data, indent=2) + "\n")
    return report


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path)
    out = parser.parse_args().out
    if out:
        out.mkdir(parents=True, exist_ok=True)
    result = {
        "three_bits": nonlinear(),
        **census(),
        "padded_31": larger_checks(),
        "simplex": check_simplex(),
        "regular": regular(out),
    }
    if out:
        (out / "census.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
