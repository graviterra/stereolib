"""Certify a signed ring table and the lengths of consecutive readings.

Run with Python 3.10+ and --cube pointing at the 32-site data directory.
No chemistry software, compiler or formal prover is invoked. All indices
start at zero and the reading order wraps from 31 to 0.
"""

import argparse
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

N = 32
N_FREE = 8
MASK = (1 << N) - 1
SAMPLE = "EZEZZEEZ"


def rank(vectors):
    """Dimension of a binary row span. Bit i means position i."""
    pivots = {}
    for row in vectors:
        while row:
            bit = row.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = row
                break
            row ^= pivots[bit]
    return len(pivots)


def parity_checks(coeffs, radices):
    """Extract necessary checks directly from the deposited integer equation.

    Each centered digit row has even coefficient sum within each sign
    pair. Its signed sum divided by two is therefore integral and smaller
    in magnitude than its radix. If the packed equation vanishes, taking
    successive residues forces every such half-sum to vanish. For signs
    s,t at one site, t = s * (1 - 2*w), with w = 1 for E. Hence modulo
    two a pair (a*s + b*t)/2 contributes (a+b)/2 + b*w.
    """
    rest = [x for pair in coeffs for x in pair]
    checks = []
    for base in radices:
        assert type(base) is int and base >= 2
        row = [(x + base // 2) % base - base // 2 for x in rest]
        rest = [(x - r) // base for x, r in zip(rest, row, strict=True)]
        assert sum(map(abs, row)) < 2 * base
        assert all((a + b) % 2 == 0 for a, b in zip(row[::2], row[1::2]))
        assert sum(row) % 4 == 0  # zero offset for this example
        checks.append(sum((b % 2) << i for i, b in enumerate(row[1::2])))
    assert not any(rest)
    assert len(checks) == rank(checks) == N - N_FREE
    return checks


def certify(cube):
    """Match the upper bound from parity to explicit witnesses for every word."""
    compiled = json.loads((cube / "compiled.json").read_text())
    lifts = json.loads((cube / "lifts.json").read_text())
    coeffs = compiled["coefficients"]
    assert len(coeffs) == N
    assert all(len(p) == 2 and all(type(a) is int for a in p) for p in coeffs)
    checks = parity_checks(coeffs, compiled["radices"])
    assert len(lifts) == 1 << N_FREE
    assert len({w[-N_FREE:] for w in lifts}) == len(lifts)
    words = {}
    for word, signs in lifts.items():
        assert len(word) == len(signs) == N
        assert all(s in (-1, 1) and t in (-1, 1) for s, t in signs)
        assert word == "".join("Z" if s == t else "E" for s, t in signs)
        assert sum(a * s + b * t for (a, b), (s, t) in zip(coeffs, signs)) == 0
        bits = sum((c == "E") << i for i, c in enumerate(word))
        assert all((bits & h).bit_count() % 2 == 0 for h in checks)
        words[bits] = word
    assert len(words) == len(lifts) and 0 in words
    # Cross-check the separately supplied eight generators.
    data = json.loads((cube / "generators.json").read_text())
    assert data["offset"] == "0" * N
    basis = [int(g[::-1], 2) for g in data["generators"]]
    assert len(basis) == rank(basis) == N_FREE and set(basis) <= words.keys()
    return words, checks


def read(bits, start, length):
    return ((bits | bits << N) >> start) & ((1 << length) - 1)


def survey(words):
    """Check all report pairs, 32 starts and 32 lengths at each start."""
    deltas = Counter(x ^ y for x, y in combinations(words, 2))
    assert set(deltas) == set(words) - {0}
    assert set(deltas.values()) == {128}
    assert min(delta.bit_count() for delta in deltas) == 8
    required = [[] for _ in range(4)]
    counts = []
    for start in range(N):
        matches = []
        for length in range(1, N + 1):
            buckets = Counter(read(x, start, length) for x in words)
            assert len(set(buckets.values())) == 1
            matches.append(max(buckets.values()))
            distance = min(read(x, start, length).bit_count() for x in deltas)
            assert (distance == 0) == (matches[-1] > 1)
            for errors, row in enumerate(required):
                if len(row) == start and distance > 2 * errors:
                    row.append(length)
        counts.append(matches)

    limits = []
    for errors, row in enumerate(required):
        assert len(row) == N
        limits.append({
            "errors": errors,
            "shortest": min(row),
            "starts": [i for i, length in enumerate(row) if length == min(row)],
            "any_start": max(row),
            "lengths": row,
        })
    assert [(r["shortest"], r["any_start"]) for r in limits] == [
        (8, 22), (17, 24), (23, 29), (30, 31)
    ]
    assert limits[0]["starts"] == [23, 24, 27]
    assert required[0].index(22) == 3 and required[0].count(22) == 1
    hidden = [x for x in deltas if read(x, 3, 21) == 0]
    assert len(hidden) == 1
    sites = [i for i in range(N) if hidden[0] >> i & 1]
    assert sites == [0, 1, 2, 24, 25, 26, 27, 31]
    first = next(x for x, word in words.items() if word.endswith(SAMPLE))
    return {
        "pairs": sum(deltas.values()),
        "windows": N * N,
        "limits": limits,
        "example": [words[first], words[first ^ hidden[0]]],
        "differences": sites,
        "matches_by_start_then_length_1_to_32": counts,
    }


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cube", required=True, type=Path)
    args = parser.parse_args()
    words, checks = certify(args.cube)
    result = {"words": len(words), "parity_checks": checks, **survey(words)}
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
