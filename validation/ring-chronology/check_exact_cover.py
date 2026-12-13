"""Cross-check exact cover, weighted parity and common-map stereochemical laws.

Run with --export DIR for examples and proof objects, --sdf-dir DIR to also
check each of the 216 molecular rows read independently from SDF records.
No external libraries or builds are needed here.
"""

import argparse
import csv
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from branch_exact_cover import analyze, encode
from exact_cover import masks, solve, verify
from parity_trellis import minimum_xor

TRIPLES = {
    "yes": ("123 125 134 156 234", 1, 6),
    "late": ("123 124 135 145 236", 1, 6),
    "no": ("123 126 135 145 234", 0, 8),
    "multiple": ("123 456 124 356 125 346", 3, 6),
    "no-odd": ("123 124 156", 0, None),
}


def _subsets(items):
    for k in range(len(items) + 1):
        yield from combinations(items, k)


def _brute(instance):
    expected = Counter(instance["universe"])
    rows = instance["sets"]
    odd = Counter()
    covers = set()
    for indices in _subsets(range(len(rows))):
        seen = Counter(item for i in indices for item in rows[i])
        if seen == expected:
            covers.add(indices)
        if all(seen[item] % 2 for item in expected):
            odd[seen.total()] += 1
    return covers, odd


def _check(instance, bridge=False):
    covers, odd = _brute(instance)
    result = solve(instance)
    assert verify(instance, result) and result["count"] == len(covers)
    decision = solve(instance, first=True)
    assert verify(instance, decision)
    for response in (decision, result):
        if covers:
            assert tuple(response["cover"]) in covers
        else:
            assert response["cover"] is None
    n, rows = masks(instance)
    best = minimum_xor(rows, (1 << n) - 1, map(int.bit_count, rows))
    if odd:
        assert (best.cost, best.count) == (min(odd), odd[min(odd)])
        assert (best.selected in covers) == (best.cost == n)
    else:
        assert best is None
    if bridge:
        report = analyze(instance)
        assert report["count"] == len(covers)
        assert (report["first_difference"] is None) == (not odd)
        assert (report["first_difference"] == report["threshold"]) == bool(covers)
        if covers:
            assert tuple(report["cover"]) in covers
        else:
            assert report["cover"] is None
        if odd:
            chosen = report["odd_cover"]
            multiplicities = Counter(x for i in chosen for x in instance["sets"][i])
            assert all(multiplicities[item] % 2 for item in instance["universe"])
    return result


def _reject(instance, result):
    try:
        verify(instance, result)
    except ValueError:
        return
    raise AssertionError(f"accepted bad proof {result}")


def _falsification():
    problem = {"universe": [0, 1, 2], "sets": [[0], [1], [2], [0, 1], [0, 1]]}
    cert = solve(problem)
    assert cert["count"] == 3
    for changes in [
        {"count": 2},
        {"cover": [0, 3]},
        {"cover": None},
        {"cover": [0, 1]},
        {"cover": [0, 1, 2, 2]},
        {"cover": [False, 1, 2]},
        {"states": {}},
    ]:
        _reject(problem, cert | changes)
    for rule in (
        ["split", "0x1"],
        ["zero", "0x4"],
        ["item", -1],
        ["item", 3],
        ["split", "0x7"],
        ["xor", "0x7"],
        ["clash", "0x4", "0x4"],
        ["clash", "0x1", "0x2"],
        ["bad"],
    ):
        _reject(
            problem,
            {"cover": None, "count": 0, "states": cert["states"] | {"0x7": rule}},
        )
    for bad in [
        {},
        {"universe": [1, 1], "sets": []},
        {"universe": [1], "sets": [[1, 1]]},
        {"universe": [1], "sets": [[0]]},
        {"universe": [1], "sets": [[True]]},
        {"universe": [[]], "sets": []},
        {"universe": [], "sets": [""]},
    ]:
        try:
            solve(bad)
        except ValueError:
            continue
        raise AssertionError("accepted malformed instance")
    print(
        "Rejected malformed instances, false counts, invalid covers and forged proof rules."
    )


def _random():
    rng = Random(943109)
    count = 0
    for n in range(4):
        u = list(range(n))
        for rows in _subsets(list(_subsets(u))):
            _check({"universe": u, "sets": list(map(list, rows))}, True)
            count += 1
    print(
        "Exhausted",
        count,
        "families on zero through three items, including empty sets.",
    )
    for t in range(600):
        universe = list(range(rng.randrange(9)))
        sets = [
            rng.sample(universe, rng.randrange(len(universe) + 1))
            for _ in range(rng.randrange(11))
        ]
        _check({"universe": universe, "sets": sets}, t < 100)
    print(
        "600 seeded indexed families, first 100 also taken through the molecular encoding."
    )
    triples = list(map(list, combinations(range(6), 3)))
    for _ in range(200):
        ins = {
            "universe": list(range(6)),
            "sets": rng.sample(triples, rng.randrange(11)),
        }
        report = analyze(ins, triples=True)
        covers, odd = _brute(ins)
        assert report["count"] == len(covers)
        assert report["first_difference"] == (4 + min(odd) // 3 if odd else None)
        assert report["minimum_witnesses"] == (odd[min(odd)] if odd else 0)
    print(
        "200 seeded three-item families checked at the first discrepancy and at threshold."
    )


def _write(folder, name, data):
    if folder:
        (folder / f"{name}.json").write_text(
            json.dumps(data, indent=2) + "\n", encoding="ascii"
        )


def _triples(folder, sdf):
    for name, (words, count, order) in TRIPLES.items():
        instance = {"universe": list("123456"), "sets": list(map(list, words.split()))}
        direct = _check(instance, True)
        assert direct["count"] == count
        report = analyze(instance, triples=True)
        assert report["first_difference"] == order and report["count"] == count
        if name == "no":
            assert direct["states"]["0x3f"][0] == "clash"
            assert report["odd_cover"] == [0, 1, 2, 4]
        left, right, chains = encode(instance, triples=True)
        # For each ordered mask tuple the conditional distributions agree
        # exactly or are disjoint. Test all supports directly via all swaps.
        tests = [m for chain in chains.values() for m in chain]
        mark = chains[-1][0]
        allowed = {
            t: {s for s in range(512) if (t & s).bit_count() % 2 == (t == mark)}
            for t in tests
        }
        conflicts = Counter(
            len(subset)
            for subset in _subsets(tests)
            if subset and not set.intersection(*(allowed[t] for t in subset))
        )
        assert min(conflicts, default=None) == order
        assert conflicts[6] == count
        tv = Fraction(conflicts[6] * factorial(6), len(tests) ** 6)
        assert Fraction(report["tv_at_threshold"]) == tv
        assert conflicts[7] == count * (len(tests) - 6)
        # A 7-tuple is either onto a conflicting 7-set, or repeats one of six.
        ordered = conflicts[7] * factorial(7) + conflicts[6] * 6 * factorial(7) // 2
        assert ordered == count * factorial(7) * (len(tests) - 3)
        if sdf and name in {"yes", "no", "late"}:
            for side, table in zip("ab", (left, right), strict=True):
                with (sdf / f"{name}-{side}.tsv").open(encoding="ascii") as stream:
                    observed = Counter(
                        row["word"] for row in csv.DictReader(stream, delimiter="\t")
                    )
                assert observed == {word + "-": n for word, n in table.items()}
        _write(folder, name, instance)
        _write(folder, name + "-proof", direct)
        _write(folder, name + "-branches", report)
        print(name, "count", count, "first", order, "TV at six", tv)
    if sdf:
        print("The 216 SDF-derived rows match, including inactive site 10.")


def _dominoes(h, w):
    cells = list(range(h * w))
    placements = [
        [i, i + d]
        for i in cells
        for d in (1, h)
        if (i % h + 1 < h if d == 1 else i + d < len(cells))
    ]
    return {"universe": cells, "sets": placements}


def _large(folder):
    for h, w, expected in [(8, 8, 12988816), (2, 60, 2504730781961)]:
        ins = _dominoes(h, w)
        proof = solve(ins)
        assert verify(ins, proof) and proof["count"] == expected
        report = analyze(ins)
        assert report["count"] == expected and report["first_difference"] == 2 * h * w
        n, rows = masks(ins)
        best = minimum_xor(rows, (1 << n) - 1, [2] * len(rows))
        assert (best.cost, best.count) == (n, expected)
        title = f"domino-{h}x{w}"
        _write(folder, title, ins)
        _write(folder, title + "-proof", proof)
        _write(folder, title + "-branches", report)
        print(
            title,
            expected,
            "covers,",
            len(proof["states"]),
            "proof states,",
            best.peak_states,
            "peak parity states,",
            report["peak_states"],
            "peak encoded states,",
            report["sites"],
            "sites, first",
            report["first_difference"],
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sdf-dir", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(exist_ok=True, parents=True)
    _falsification()
    _triples(args.export, args.sdf_dir)
    _random()
    _large(args.export)
