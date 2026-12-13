"""Count parity-ring signings and recover the projected integer lattices."""

import argparse
import json
import subprocess
import sys
from collections import Counter, defaultdict
from itertools import accumulate, combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

TOOLS = Path(__file__).resolve().parents[2] / "tools"
sys.path.insert(0, str(TOOLS))
from affine_ring_closure import for_json, pack
from check_shadow_closure import project, saturated_basis
from check_table_closure import signed_sums
from contact_codes import basis
from parity_ring_closure import NORMALS, _equations, compile_table, witness

# The six columns from ContactEight, written in vertex order.
COLUMNS = (
    (1, -1, 0, 0, 0, 1, 1, 0),
    (1, -1, 0, 1, 1, 0, -1, 1),
    (1, -1, 1, -1, 0, -1, 0, -1),
    (1, 1, -1, -1, 1, 0, 0, 1),
    (1, 1, 1, 0, -1, 1, -1, 0),
    (1, 1, 1, 1, -1, -1, 1, 1),
)


def dot(row, signs):
    return sum(x * s for x, s in zip(row, signs, strict=True))


def eight():
    actual = {
        v
        for v in product((-1, 0, 1), repeat=8)
        if all(dot(row, v) == 0 for row in NORMALS)
    }
    assert actual == {(0,) * 8, *COLUMNS, *(tuple(-x for x in v) for v in COLUMNS)}
    assert len(saturated_basis(COLUMNS)) == 6
    assert all(sum(v) % 2 == 0 for v in actual)
    twice = tuple(map(sum, zip(*COLUMNS, strict=True)))
    assert twice == (6, 0, 2, 0, 0, 0, 0, 2)
    return {"ternary_points": len(actual), "integer_point": [x // 2 for x in twice]}


def twelve():
    indices = [0, 1, 2, 3, 4, 9, 30, 47, 53, 19, 56, 34]
    rows = [tuple(1 - 2 * ((j >> i) & 1) for j in indices) for i in range(6)]
    rows += [tuple(1 - 2 * (j.bit_count() % 2) for j in indices), (1,) * 12]
    # These four linear equations contain the rows. Exhaust their sign section.
    solutions = set()
    for a, b, c, d, e, f, g, h in product((-1, 1), repeat=8):
        s = (
            a,
            b,
            c,
            d,
            e,
            f,
            g,
            h,
            2 * a + 2 * b - 2 * c - e - 2 * f + g + h,
            2 * b - e - f + g,
            2 * a + 2 * b - 2 * d - 2 * e - f + g + h,
            2 * a - e - f + h,
        )
        if set(s) <= {-1, 1}:
            solutions.add(s)
    assert solutions == {*rows, *(tuple(-x for x in s) for s in rows)}
    assert len(solutions) == 16 and all(s.count(-1) % 2 == 0 for s in solutions)
    # Each negative indicator is (1-row)/2, so their half-sum is in the span.
    twice = [column.count(-1) for column in zip(*rows, strict=True)]
    assert all(x % 2 == 0 for x in twice)
    point = [x // 2 for x in twice]
    assert sum(point) == 17
    sat = saturated_basis(rows)
    assert len(sat) == 8 and any(x.bit_count() % 2 for x in sat)
    return {"sign_points": len(solutions), "rank": len(sat), "integer_point": point}


def single(n, parity, released):
    data = {"lengths": [n], "parity": str(parity), "release": ["1"] if released else []}
    result = compile_table(data)
    # At fixed word w each pair contributes ±(a+(-1)^w b). Cache every
    # half-word. A signed_sums index marks the negative signs in order,
    # so even left indices take the first arm positive, fixing reversal.
    k = n // 2

    def halves(pairs):
        for digits in product("01", repeat=len(pairs)):
            weights = [
                a + (b if c == "0" else -b)
                for (a, b), c in zip(pairs, digits, strict=True)
            ]
            yield "".join(digits), signed_sums(weights)

    right = list(halves(result["coefficients"][k:]))
    histogram = Counter()
    signs = []
    for u, left in halves(result["coefficients"][:k]):
        by_sum = defaultdict(list)
        for i in range(0, len(left), 2):
            by_sum[left[i]].append(i)
        for v, sums in right:
            matches = [
                i | (j << k) for j, s in enumerate(sums) for i in by_sum.get(-s, ())
            ]
            word = u + v
            if word.count("1") % 2 != parity:
                assert not matches
                continue
            assert matches
            histogram[len(matches)] += 1
            pairs = witness(result, word)
            assert "".join("01"[a != b] for a, b in pairs) == word
            assert {x for pair in pairs for x in pair} <= {-1, 1}
            assert sum((a < 0) << i for i, (a, _) in enumerate(pairs)) in matches
            for mask in matches:
                row = []
                for i, c in enumerate(word):
                    a = 1 - 2 * (mask >> i & 1)
                    row.extend((a, a if c == "0" else -a))
                signs.append(row)
    assert sum(histogram.values()) == 2 ** (n - 1)
    excess = sum((m - 1) * c for m, c in histogram.items())
    if not released:
        assert excess == 0
    elif n <= 10:
        assert excess == 33 << (n - 8)
    else:
        assert max(histogram) == 2 and excess == 13 + n % 2
    sat = saturated_basis(signs)
    assert len(sat) == n + ((6 if n <= 10 else 4) if released else 0)
    image = basis(project(x, n) for x in sat)
    expected = basis([3 << i for i in range(n - 1)] + ([1] if released else []))
    assert image == expected and len(image) == result["projected_saturation_rank"]
    return dict(sorted(histogram.items()))


def multiple(data, out=None):
    result = compile_table(data)
    lengths, parity = data["lengths"], data["parity"]
    starts = list(accumulate(lengths, initial=0))[:-1]
    n = sum(lengths)
    assert result["sites"] == n == len(result["coefficients"])
    releases = basis(int(s[::-1], 2) for s in data["release"])
    assert basis(int(s[::-1], 2) for s in result["release_basis"]) == releases
    kernel = [
        3 << (start + j)
        for start, size in zip(starts, lengths, strict=True)
        for j in range(size - 1)
    ]
    # Lift each desired block parity change at its first site.
    changes = [
        sum(1 << start for i, start in enumerate(starts) if v >> i & 1)
        for v in releases
    ]
    expected = basis(kernel + changes)
    weights = [x for pair in result["coefficients"] for x in pair]
    samples = []
    lifts = defaultdict(list)

    def sample(reverse=None, direction=0, column=()):
        signs = [0] * (2 * n)
        for i, (start, size, bit) in enumerate(
            zip(starts, lengths, parity, strict=True)
        ):
            for j in range(size):
                # A zero vertex sum permits two orientations. At a nonzero
                # sum both incident arms have the prescribed sign.
                x = column[j] if direction >> i & 1 and j < 8 else 0
                a = x or (1 - 2 * (start + j == reverse))
                b = x or -a
                flip = j == 0 and size % 2 != int(bit)
                signs[2 * (start + j)] = -a if flip else a
                signs[2 * (start + (j - 1) % size) + 1] = b
        assert set(signs) <= {1, -1} and dot(weights, signs) == 0
        pairs = list(zip(signs[::2], signs[1::2], strict=True))
        word = "".join("ZE"[s != t] for s, t in pairs)
        for start, size, bit in zip(starts, lengths, parity, strict=True):
            assert word[start : start + size].count("E") % 2 == int(bit)
        model = witness(result, word)
        assert "".join("ZE"[s != t] for s, t in model) == word
        samples.append(signs)
        lifts[word].append(pairs)

    # The first n+1 signings span the kernel of all vertex sums, even
    # for one-site blocks. The remaining signings cover each real direction.
    sample()
    for j in range(n):
        sample(reverse=j)
    for v in releases:
        for col in COLUMNS:
            sample(direction=v, column=col)
    sat = saturated_basis(samples)
    assert len(sat) == n + 6 * len(releases)
    # Verify the upper bound too. No direction outside the sampled span
    # satisfies all the individual equations, and the mixed radices are
    # large enough to enforce every equation on sign inputs.
    rows = list(_equations(lengths, parity, releases))
    assert all(dot(row, s) == 0 for s in samples for row in rows)
    assert len(saturated_basis(rows)) == 2 * n - len(sat)
    assert pack(rows, 2 * n) == result["coefficients"]
    image = basis(project(x, n) for x in sat)
    assert image == expected and len(image) == result["projected_saturation_rank"]
    words = [int(w.translate(str.maketrans("ZE", "01"))[::-1], 2) for w in lifts]
    assert basis(x ^ words[0] for x in words) == basis(kernel)
    assert result["word_rank"] == len(kernel)
    if out:
        out.mkdir(parents=True, exist_ok=True)
        for name, obj in (
            ("table", data),
            ("compiled", for_json(result)),
            ("lifts", lifts),
            ("shadow", [f"{x:0{n}b}"[::-1] for x in image]),
        ):
            (out / f"{name}.json").write_text(json.dumps(obj) + "\n", encoding="ascii")
    return {
        "sites": n,
        "sign_rank": len(sat),
        "word_rank": len(kernel),
        "projected_saturation_rank": len(image),
    }


def spaces():
    tested = 0
    for width in (2, 3):
        subspaces = {
            basis(vectors)
            for size in range(width + 1)
            for vectors in combinations(range(1, 1 << width), size)
        }
        assert len(subspaces) == {2: 5, 3: 16}[width]
        for vectors in sorted(subspaces):
            multiple(
                {
                    "lengths": [8, 9, 10][:width],
                    "parity": "010"[:width],
                    "release": [f"{x:0{width}b}"[::-1] for x in vectors],
                }
            )
            tested += 1
    return tested


def cli():
    # Fifty simultaneous directions crossing fifty more blocks make
    # the packed integers long enough to require hexadecimal encoding.
    data = {
        "lengths": [8] * 100,
        "parity": "01" * 50,
        "release": ["1" * 50 + f"{1 << j:050b}" for j in range(50)],
    }
    word = ("0" * 15 + "1") * 50
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "table.json"
        path.write_text(json.dumps(data), encoding="ascii")
        output = subprocess.run(
            [
                sys.executable,
                "-B",
                str(TOOLS / "parity_ring_closure.py"),
                "--input",
                str(path),
                "--word",
                word,
            ],
            capture_output=True,
            check=True,
        )
    result = json.loads(output.stdout)
    assert result["coefficient_encoding"] == "hex"
    pairs = witness(result, word)
    assert pairs == list(map(tuple, result["lift"]))
    assert "".join("01"[a != b] for a, b in pairs) == word
    original = compile_table(data)
    assert result["coefficients"] == for_json(original)["coefficients"]
    assert (
        dot(
            [x for p in original["coefficients"] for x in p],
            [s for p in pairs for s in p],
        )
        == 0
    )
    return {"sites": result["sites"], "encoding": result["coefficient_encoding"]}


def invalid():
    valid = {"lengths": [8, 1], "parity": "01", "release": ["10"]}
    bad = [
        None,
        {},
        {**valid, "extra": 0},
        {**valid, "lengths": "81"},
        {**valid, "lengths": [8, True]},
        {**valid, "lengths": [8, 0]},
        {"lengths": [1], "parity": "0", "release": []},
        {**valid, "parity": "Z1"},
        {**valid, "parity": "1"},
        {**valid, "release": "10"},
        {**valid, "release": [10]},
        {**valid, "release": ["0E"]},
        {**valid, "release": ["110"]},
        {**valid, "release": ["01"]},
        {**valid, "lengths": [7, 2]},
    ]
    for data in [*bad, valid]:
        try:
            compile_table(data, max_sites=8 if data is valid else None)
        except ValueError:
            continue
        raise AssertionError(data)
    result = compile_table(valid, max_sites=9)
    words = [None, "0" * 8, "0" * 8 + "E", "0" * 9, "1" + "0" * 7 + "1", "?" * 9]
    for word in words:
        try:
            witness(result, word)
        except ValueError:
            continue
        raise AssertionError(word)
    return len(bad) + 1 + len(words)


def run(out=None):
    singles = {}
    for n in range(8, 14):
        full = single(n, 0, True)
        assert single(n, 1, True) == full
        for parity in (0, 1):
            assert single(n, parity, False) == {1: 2 ** (n - 1)}
        singles[n] = full
    examples = {
        "linked": {"lengths": [8, 9], "parity": "01", "release": ["11"]},
        "dependent": {
            "lengths": [9, 8, 11],
            "parity": "101",
            "release": ["110", "011", "101", "110", "000"],
        },
        "fixed": {"lengths": [1, 8, 3, 1, 9], "parity": "11100", "release": ["01001"]},
    }
    return {
        "eight": eight(),
        "twelve": twelve(),
        "released_multiplicities": singles,
        "multiple_spaces": spaces(),
        "examples": {
            key: multiple(data, out / key if out else None)
            for key, data in examples.items()
        },
        "invalid_inputs": invalid(),
        "cli": cli(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out", type=Path, help="export representative multiple-block examples"
    )
    print(json.dumps(run(parser.parse_args().out), indent=2))
