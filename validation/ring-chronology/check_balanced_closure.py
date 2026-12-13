"""Replay the parity, cut, orientation and registered projection certificates."""

import argparse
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
from affine_ring_closure import null_basis
from balanced_ring_closure import build, compile_table, lift
from contact_codes import basis, bits, transpose
from signed_ring_flow import orient


def rejected(function, *args):
    try:
        function(*args)
    except ValueError:
        return
    raise AssertionError(f"{function.__name__} accepted an invalid input")


def boundary_check(columns, d, syndrome):
    """Recover the binary checks and affine translation from the scalar pairs."""
    vectors, coeffs = build(columns, d, syndrome)
    base = len(columns) + 1
    start = 0
    for h, pair, (a, b) in zip(columns, vectors, coeffs, strict=True):
        support = []
        for s, vector in zip((1, -1), pair, strict=True):
            assert len(dict(vector)) == len(vector)
            assert all(0 <= i <= d and t in (-1, 1) for i, t in vector)
            assert not sum(t for _, t in vector)
            support.append(sum(1 << i for i, _ in vector))
            assert a + s * b == 2 * sum(t * base**i for i, t in vector if i < d)
        assert support[0] ^ support[1] == h | ((h.bit_count() % 2) << d)
        start ^= support[0]
    assert start == syndrome | ((syndrome.bit_count() % 2) << d)
    return vectors, coeffs


def cuts():
    results = {}
    for v in range(6, 13):
        d = v - 1
        columns = [h for h in range(1, 1 << d) if h.bit_count() <= 4]
        vectors, _ = boundary_check(columns, d, 0)
        edges = [[sum(1 << i for i, _ in a) for a in pair] for pair in vectors]
        assert len(edges) == comb(v, 2) + comb(v, 4)
        minima = {}
        for mask in range(1, 1 << d):  # each cut up to complementation
            s = min(mask.bit_count(), v - mask.bit_count())
            t = v - s
            capacity = sum(
                (a & mask).bit_count() == (b & mask).bit_count() == 1 for a, b in edges
            )
            assert 2 * capacity >= s * (t - 2 * (v % 2 == 0)) + s * (s - 1) * (
                (t - 1) ** 2 // 4
            )
            need = s if v == 6 else ((v - 1) // 2 if s == 1 else s * ((v + 1) // 2))
            assert capacity >= need
            minima[s] = min(minima.get(s, capacity), capacity)
        results[v] = minima
    return results


def test_tables(rng):
    counts = Counter()
    for n in [*range(2, 14), 31, 48, 103]:
        for rank in range(n + 1):
            if n > 13 and rank > 6 and n - rank > 6:
                continue
            # Systematic for generation only. Randomize the positions and duplicate rows.
            positions = rng.sample(range(n), n)
            rows = [(1 << i) | (rng.getrandbits(n - rank) << rank) for i in range(rank)]
            rows = [
                sum(((row >> j) & 1) << i for j, i in enumerate(positions))
                for row in rows
            ]
            offset = rng.getrandbits(n)
            result = compile_table(
                {
                    "offset": bits(offset, n),
                    "generators": [bits(row, n) for row in rows + rows[:2]],
                }
            )
            assert result["forced_Z"] == 0
            counts[result["method"]] += 1
            if result["method"] == "Euler":
                checks = [int(x[::-1], 2) for x in result["checks"]]
                assert basis(checks) == basis(null_basis(rows, n))
                assert max(x.bit_count() for x in transpose(checks, n)) <= (
                    3 if rank <= 5 else 4
                )
                for i, row in enumerate(checks):
                    z = sum(
                        ((a == i) ^ (b == i)) << j
                        for j, ((a, b), _) in enumerate(result["edges"])
                    )
                    e = sum(
                        ((a == i) ^ (b == i)) << j
                        for j, (_, (a, b)) in enumerate(result["edges"])
                    )
                    assert (
                        z ^ e == row
                        and (z.bit_count() ^ (offset & row).bit_count()) % 2 == 0
                    )
            else:
                d = n - rank
                assert d in (5, 6)
                checks = transpose(result["columns"], d)
                assert basis(checks) == basis(null_basis(rows, n))
                assert result["syndrome"] == sum(
                    ((x & offset).bit_count() % 2) << j for j, x in enumerate(checks)
                )
    return counts


def exercise(rng):
    rejected(orient, [(0, 1), (2, 3)], [1, 1, -1, -1])
    rejected(orient, [(0, 1)], [0, 0])
    rejected(build, list(range(2, 128)), 7)
    rejected(build, [1] * 5, 5)
    for d in range(2, 7):
        full = list(range(1, 1 << d))
        for cols in (full, full[:-1]):
            word = "".join(rng.choices("EZ", k=len(cols)))
            rhs = reduce(
                xor, (x for x, c in zip(cols, word, strict=True) if c == "E"), 0
            )
            witness = lift(cols, d, word, rhs)
            assert all(
                (s != t) == (c == "E") for (s, t), c in zip(witness, word, strict=True)
            )
    rejected(build, [1] * 6, 6, -1)
    reports = {}
    for d in range(5, 11):
        all_columns = list(range(1, 1 << d))
        checks = transpose(all_columns, d)
        rows = null_basis(checks, len(all_columns))
        table = {
            "offset": "0" * len(all_columns),
            "generators": [bits(x, len(all_columns)) for x in rows],
        }
        assert compile_table(table)["method"] == "balanced"
        sizes = []
        for columns in (
            all_columns,
            [0, 0]
            + [x for x in all_columns if x.bit_count() <= 4]
            + [rng.choice(all_columns) for _ in range(100)]
            + [all_columns[-1]] * 7,
        ):
            columns = columns.copy()
            rng.shuffle(columns)
            word = "".join(rng.choices("EZ", k=len(columns)))
            syndrome = reduce(
                xor, (h for h, c in zip(columns, word, strict=True) if c == "E"), 0
            )
            _, coeffs = boundary_check(columns, d, syndrome)
            signs = lift(columns, d, word, syndrome)
            assert all(
                s in (-1, 1) and t in (-1, 1) and (s != t) == (c == "E")
                for (s, t), c in zip(signs, word, strict=True)
            )
            assert (
                sum(a * s + b * t for (a, b), (s, t) in zip(coeffs, signs, strict=True))
                == 0
            )
            rejected(lift, columns, d, word, syndrome ^ 1)
            sizes.append(len(columns))
        reports[d] = sizes
    return reports


def thirty_one(out):
    from check_hamming_projection import verify

    columns = list(range(1, 32))
    _, coeffs = boundary_check(columns, 5, 0)
    dual = {
        sum(((x & h).bit_count() % 2) << i for i, h in enumerate(columns))
        for x in columns
    }
    assert len(dual) == 31 and {x.bit_count() for x in dual} == {16}
    triples = {(a, b, a ^ b) for a, b in combinations(columns, 2) if b < a ^ b}
    assert len(triples) == 155
    examples = {}
    for triple in [(), *sorted(triples)]:
        for flip in (0, 1):
            word = "".join("ZE"[(i in triple) ^ flip] for i in columns)
            examples[word] = lift(columns, 5, word)
    assert len(examples) == 312
    rejected(lift, columns, 5, "E" + 30 * "Z")
    if out is not None:
        out.mkdir(exist_ok=True, parents=True)
        (out / "31-signs.json").write_text(
            json.dumps({"coefficients": coeffs, "signs": examples}, sort_keys=True)
            + "\n",
            encoding="ascii",
        )
    return {
        "sites": 31,
        "dimension": 26,
        "words": 2**26,
        "dual_minimum": 16,
        "weight_three_words": len(triples),
        "max_abs_coefficient": max(abs(x) for pair in coeffs for x in pair),
        "projection": verify(coeffs, examples, out),
    }


def golay(n, out):
    from check_golay_closure import letters, words
    from check_hamming_projection import verify
    from golay_ring_closure import build as golay_build
    from golay_ring_closure import lift as golay_lift

    gens, code, _ = words(n)
    _, coeffs = golay_build(n)
    shift = 12345
    result = compile_table(
        {"offset": bits(shift, n), "generators": [bits(x, n) for x in reversed(gens)]}
    )
    assert (
        result["method"] == "Golay"
        and result["coefficients"] == golay_build(n, shift)[1]
    )
    examples = {
        word: golay_lift(word) for word in (letters(v, n) for v in sorted(code))
    }
    assert len(examples) == 4096
    if out is not None:
        out.mkdir(exist_ok=True, parents=True)
        (out / f"{n}-signs.json").write_text(
            json.dumps({"coefficients": coeffs, "signs": examples}, sort_keys=True)
            + "\n",
            encoding="ascii",
        )
    return verify(coeffs, examples, out)


def check_interface(rng):
    """Check the output-size guard and the two frame orders for permuted codes."""
    from check_golay_closure import words
    from golay_ring_closure import build as golay_build
    from golay_ring_closure import reorder

    large = {
        "offset": "0" * 700,
        "generators": ["1" * 693 + "0" * i + "1" + "0" * (6 - i) for i in range(7)],
    }
    try:
        compile_table(large, max_sites=2048)
    except ValueError as exc:
        assert "2779 sites" in str(exc)
    else:
        raise AssertionError("padding should require opt-in")
    results = {}
    for n in (23, 24):
        gens, _, _ = words(n)
        for _ in range(40):
            order = rng.sample(range(n), n)
            rows = reorder(gens, order)
            offset = rng.getrandbits(n)
            result = compile_table(
                {"offset": bits(offset, n), "generators": [bits(x, n) for x in rows]}
            )
            assert result["forced_Z"] == 0
            mapping = result["cyclic_positions"]
            assert sorted(mapping) == list(range(n)) and reorder(gens, mapping) == rows
            coeffs = golay_build(n)[1]
            expected = [
                (coeffs[j][0], (-1 if offset >> i & 1 else 1) * coeffs[j][1])
                for i, j in enumerate(mapping)
            ]
            assert result["coefficients"] == expected
        results[n] = 40
    return results


def load_bounds():
    # All affine Boolean functions on F_2^5. No check of weight 1, 2
    # or 3 can vanish, so the 26 checks require at least 104 incidences.
    labels = [x | 32 for x in range(32)]
    assert len(set(labels)) == 32 and 4 * 26 > 3 * 32
    generators = transpose(labels, 6)
    table = {"offset": "0" * 32, "generators": [bits(x, 32) for x in generators]}
    checks = compile_table(table)["checks"]
    assert len(checks) == 26 and min(x.count("1") for x in checks) >= 4
    assert max(sum(int(c) for c in col) for col in zip(*checks, strict=True)) == 4
    return {"rank": 6, "length": 32, "maximum_load": 4}


def hidden_basis(rng):
    """Scramble rows and coordinates, then add nearly the full error budget."""
    results = {}
    for d in range(7, 11):
        core = [x for x in range(1, 1 << d) if x.bit_count() <= 4]
        extra = [x for x in range(1, 1 << d) if x.bit_count() > 4]
        trials = 0
        for count in [0, comb(d - 3, 3) - 1]:
            for _ in range(3):
                cols = core + rng.sample(extra, count) + [0, 0, core[0]]
                rng.shuffle(cols)
                n = len(cols)
                checks = transpose(cols, d)
                rows = null_basis(checks, n)
                offset = rng.getrandbits(n)
                data = {
                    "offset": bits(offset, n),
                    "generators": [bits(row, n) for row in rows],
                }
                result = compile_table(data)
                assert result["method"] == "balanced" and result["forced_Z"] == 0
                actual = transpose(result["columns"], d)
                assert basis(actual) == basis(checks)
                assert result["syndrome"] == sum(
                    ((x & offset).bit_count() % 2) << i for i, x in enumerate(actual)
                )
                word = "".join("ZE"[int(z)] for z in data["offset"])
                signs = lift(result["columns"], d, word, result["syndrome"])
                assert (
                    sum(
                        a * s + b * t
                        for (a, b), (s, t) in zip(
                            result["coefficients"], signs, strict=True
                        )
                    )
                    == 0
                )
                trials += 1
        results[d] = trials
    return results


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        help="also serialize structures and verify their E/Z readings with RDKit",
    )
    args = parser.parse_args()
    rng = Random(709)
    result = {
        "minimum_forced_edges": cuts(),
        "affine_samples": test_tables(rng),
        "ranks_and_lengths": exercise(rng),
        "permutations": check_interface(rng),
        "sharp_load": load_bounds(),
        "hidden_bases": hidden_basis(rng),
        "example": thirty_one(args.out),
        "golay": [golay(n, args.out) for n in (23, 24)],
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
