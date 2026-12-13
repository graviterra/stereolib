"""Check table lifts, count small sign sections, and verify the chained lookup."""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import for_json
from table_ring_closure import TABLES, NoCertificate, compile_table


def signed_sums(weights):
    sums = [0]
    for w in weights:
        sums = [s + w for s in sums] + [s - w for s in sums]
    return sums


def verify(words, method, *, count=True, out=None):
    data = {"words": list(words)}
    result = compile_table(data)
    assert result["method"] == method
    n = len(words[0])
    weights = [w for pair in result["coefficients"] for w in pair]
    assert len(weights) == 2 * n and result["sites"] == n
    expected = {w.translate(str.maketrans("01", "ZE")) for w in words}
    assert set(result["lifts"]) == expected
    for word, pairs in result["lifts"].items():
        assert "".join("ZE"[a != b] for a, b in pairs) == word
        signs = [s for pair in pairs for s in pair]
        assert set(signs) <= {-1, 1}
        assert sum(a * b for a, b in zip(weights, signs, strict=True)) == 0
    if count:
        # The displayed lifts and their negatives are distinct. Count every
        # zero of the packed equation independently, retaining multiplicities.
        left = Counter(signed_sums(weights[:n]))
        assert sum(left[-s] for s in signed_sums(weights[n:])) == 2 * len(words)
    if out is not None:
        out.mkdir(parents=True, exist_ok=True)
        for name, obj in (("table", data), ("compiled", for_json(result))):
            (out / f"{name}.json").write_text(json.dumps(obj) + "\n", encoding="ascii")
    return result


def transitions():
    # Digit positions from the mathematical construction, independent of FORMATS.
    formats = {1: ((0, 1),), 2: ((0, 1), (2, 4)), 3: ((0, 5), (1, 3), (2, 4))}

    def read(x, pairs):
        return sum(((x >> i ^ x >> j) & 1) << k for k, (i, j) in enumerate(pairs))

    for d, pairs in formats.items():
        for u, v in product(range(1 << d), repeat=2):
            x, y = TABLES[d][u, v]
            assert 0 <= min(x, y) <= max(x, y) < 2 ** (2 * d + 1)
            assert (read(x, pairs), read(y, pairs)) == (u, v)
            if d < 3:
                assert y - x == (1 if d == 1 else 9)
            else:
                assert (y - x) % 133 == 43
                for carry in (0, 1):
                    if carry:
                        y, x = TABLES[d][v, u]
                    assert (read(x, pairs), read(y, pairs)) == (u, v)
                    assert y - x + 133 * (y < x) == 43 + 47 * carry

    # Run every ordered transition through a single integer sum, then
    # recover each digit by modular inversion, including the terminal bit.
    # Repeat one transition so the last carry is nonzero.
    steps = [*product(range(8), repeat=2), (0, 4)]
    m = len(steps)
    carry = total = target = 0
    digits = []
    for j, (u, v) in enumerate(steps):
        if carry:
            y, x = TABLES[3][v, u]
        else:
            x, y = TABLES[3][u, v]
        carry = int(y < x)
        weight = 133**j * 47 ** (m - j)
        total += weight * y
        target += weight * (x + 43)
        digits.append(y)
    total += carry * 47 * 133**m
    assert total == target
    for j, digit in enumerate(digits):
        factor = 47 ** (m - j)
        assert (total * pow(factor, -1, 133)) % 133 == digit
        total = (total - digit * factor) // 133
    assert total == 47 * carry == 47


def invalid():
    cases = [
        None,
        {},
        {"words": []},
        {"words": "01"},
        {"words": [1]},
        {"words": ["E"]},
        {"words": ["ZE", "EEE"]},
        {"words": ["1E"]},
        {"words": ["02"]},
        {"words": ["01", "ZE"]},
        {"words": ["00"], "k": 1},
    ]
    valid = {"words": ["01"]}
    limits = [{"trials": -1}, {"search_bits": True}, {"max_sites": 1}]
    for data, options in [(c, {}) for c in cases] + [(valid, kw) for kw in limits]:
        try:
            compile_table(data, **options)
        except ValueError as exc:
            assert not isinstance(exc, NoCertificate)
        else:
            raise AssertionError((data, options))
    for options in ({"trials": 0}, {"search_bits": 2}):
        try:
            compile_table({"words": ["00", "01", "10"]}, **options)
        except NoCertificate:
            continue
        raise AssertionError(options)
    return len(cases) + len(limits)


def cluster(n, r, s, out=None):
    rng = Random(8100 + s)
    active = sorted(rng.sample(range(n), s))
    base = rng.choices("ZE", k=n)
    words = []
    for value in rng.sample(range(1 << s), r):
        row = base.copy()
        for j, i in enumerate(active):
            row[i] = "ZE"[value >> j & 1]
        words.append("".join(row))
    # Move three words off the majority pattern on the constant sites.
    for j in range(3):
        words[j] = words[j].translate(str.maketrans("ZE", "EZ"))
    result = verify(words, "cluster", count=False, out=out)
    assert result["active_sites"] == active
    assert result["exception_rows"] == [0, 1, 2]
    assert any(base[i] == "E" for i in range(n) if i not in active)
    return result["chained_triples"]


def run(out=None):
    transitions()
    exhaustive = 0
    for n in range(2, 5):
        universe = ["".join(w) for w in product("ZE", repeat=n)]
        for r in range(1, n + 1):
            for words in combinations(universe, r):
                verify(words, "branch")
                exhaustive += 1
    rng = Random(817)
    random_tables = 0
    for n in range(5, 11):
        for _ in range(25):
            # Odd cardinality greater than one excludes every affine table.
            r = rng.choice(range(3, n + 1, 2))
            verify([f"{x:0{n}b}" for x in rng.sample(range(1 << n), r)], "branch")
            random_tables += 1
    words = [f"{x:012b}" for x in Random(2927).sample(range(1 << 12), 15)]
    span = verify(words, "span", out=out / "span" if out else None)
    assert cluster(37, 41, 7) == 0
    assert cluster(64, 72, 13) == 4
    assert cluster(64, 73, 14) == 4
    assert cluster(160, 187, 39, out / "chain" if out else None) == 13
    return {
        "exhaustive_tables": exhaustive,
        "random_nonaffine_tables": random_tables,
        "span": {"sites": 12, "words": len(words), "attempt": span["attempt"]},
        "clusters": 4,
        "chain": {"sites": 160, "words": 187, "triples": 13},
        "transitions": [4, 16, 64],
        "invalid_inputs": invalid(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, help="write span and chain examples")
    print(json.dumps(run(parser.parse_args().out), indent=2))
