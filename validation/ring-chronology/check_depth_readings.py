"""Check the eight binary readings that recover a ring's hidden depth signs.

No dependencies. Pass --examples PATH to cross-check the coordinate study's
full/compiled.json and full/lifts.json. All site numbers in the report are
one-based. Opposite signs read E, equal signs read Z.
"""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, product
from pathlib import Path

WEIGHTS = (78, 54, -91, 99, 19, -23, -1, -143)
SITES = tuple(range(1, 9))
SKIP = (2, 7)
COMPARE = ((1, 2), (1, 4))


def solutions():
    """Enumerate both orientations and retain the one with s1 positive."""
    coefficients = list(zip(WEIGHTS, WEIGHTS[1:] + WEIGHTS[:1], strict=True))
    records = defaultdict(list)
    for signs in product((-1, 1), repeat=16):
        pairs = list(zip(signs[::2], signs[1::2], strict=True))
        height = sum(
            a * s + b * t for (a, b), (s, t) in zip(coefficients, pairs, strict=True)
        )
        if height == 0 and signs[0] == 1:
            word = "".join("Z" if s == t else "E" for s, t in pairs)
            records[word].append(pairs)
    return coefficients, records


def readings(first, tests):
    return tuple(first[i - 1] == first[j - 1] for i, j in tests)


def verify(examples=None):
    coefficients, records = solutions()
    if examples is not None:
        folder = examples / "full"
        compiled = json.loads((folder / "compiled.json").read_text())
        lifts = json.loads((folder / "lifts.json").read_text())
        assert compiled["coefficients"] == [list(pair) for pair in coefficients]
        assert set(lifts) == set(records)
        for word, rows in records.items():
            assert sorted(lifts[word]) == sorted(
                [list(pair) for pair in row] for row in rows
            )

    assert set(records) == {
        "".join(w) for w in product("EZ", repeat=8) if w.count("E") % 2 == 0
    }
    assert Counter(map(len, records.values())) == {1: 97, 2: 29, 3: 2}
    assert sorted(w for w, rows in records.items() if len(rows) == 3) == [
        "EEEZZZEZ",
        "EZZZZZEZ",
    ]
    rows = [
        (word, tuple(s for s, _ in pairs))
        for word, group in records.items()
        for pairs in group
    ]

    # Each fixed pair of sites tests equality of the two first arms. A plan
    # may keep any six E/Z letters and add two distinct such comparisons.
    pairs = list(combinations(SITES, 2))
    plans = list(combinations(pairs, 2))
    success = {}
    for omit in pairs:
        buckets = defaultdict(list)
        for word, first in rows:
            buckets["".join(word[i - 1] for i in SITES if i not in omit)].append(first)
        collisions = [p for group in buckets.values() for p in combinations(group, 2)]
        separated = {
            pair: {
                k
                for k, (a, b) in enumerate(collisions)
                if readings(a, [pair]) != readings(b, [pair])
            }
            for pair in pairs
        }
        success[omit] = [
            (x, y)
            for x, y in plans
            if len(separated[x] | separated[y]) == len(collisions)
        ]
    assert COMPARE in success[SKIP]
    assert sum(map(len, success.values())) == 111
    assert sum(bool(v) for v in success.values()) == 14
    assert (
        len(
            {
                (word[:1] + word[2:6] + word[7:], readings(s, COMPARE))
                for word, s in rows
            }
        )
        == len(rows)
        == 161
    )

    # Split the last site into a path. The outside arms are unchanged.
    # Test the product formula and the explicit inverse for small paths.
    sizes = {}
    for k in range(5):
        keys = set()
        for word, group in records.items():
            for signs in group:
                for inside in product((-1, 1), repeat=k):
                    first, last = signs[-1]
                    starts = (first,) + tuple(-t for t in inside)
                    ends = inside + (last,)
                    path = tuple(s * t for s, t in zip(starts, ends, strict=True))
                    arm = first
                    for i, value in enumerate(path):
                        assert arm == starts[i]
                        assert arm * value == ends[i]
                        arm = -arm * value
                    parity = (-1) ** (path.count(-1) + k)
                    assert parity == first * last
                    key = (
                        word[0] + word[2:6],
                        path,
                        readings([s for s, _ in signs], COMPARE),
                    )
                    assert key not in keys
                    keys.add(key)
        assert len(keys) == 161 * 2**k
        sizes[8 + k] = len(keys)

    return {
        "words": len(records),
        "signings_up_to_reversal": len(rows),
        "six_letter_plans_tested": len(pairs) * len(plans),
        "successful_plans": sum(map(len, success.values())),
        "successful_omissions": sum(bool(v) for v in success.values()),
        "omit": SKIP,
        "compare_first_arms": COMPARE,
        "example": [
            {
                "first_signs": "".join("+" if s > 0 else "-" for s in first),
                "matches": readings(first, COMPARE),
            }
            for word, first in rows
            if word == "EZZZZZEZ"
        ],
        "subdivision_sizes": sizes,
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", type=Path)
    print(json.dumps(verify(parser.parse_args().examples), indent=2))
