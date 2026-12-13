"""Check the compiler against independent input semantics and its xy drawings."""

import argparse
import json
import sys
from collections import Counter
from itertools import product
from math import prod
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import exact_cover
from polyene_closure import compile_ring
from polyene_projection import candidates, increments, oriented, possible_signs, total
from render_polyene_closure import render


def bits(n):
    return product((0, 1), repeat=n)


def word(v):
    return "".join("ZE"[i] for i in v)


def truth(data):
    answer = Counter()
    if "edges" in data:
        edges = data["edges"]
        keys = list(dict.fromkeys(i for u, v, _ in edges for i in (u, v)))
        for val in bits(len(keys)):
            s = dict(zip(keys, val, strict=True))
            answer[word(s[u] ^ s[v] ^ f for u, v, f in edges)] += 1
    elif "sets" in data:
        for assignment in bits(len(data["sets"])):
            counts = Counter(
                i
                for index, row in enumerate(data["sets"])
                if assignment[index]
                for i in row
            )
            if counts == Counter(data["universe"]):
                answer[word(assignment)] = 2
        assert 2 * exact_cover.solve(data)["count"] == answer.total()
    else:
        for assignment in bits(data["width"]):
            count = prod(
                table["allowed"].count(
                    "".join(str(assignment[i]) for i in table["columns"])
                )
                for table in data["constraints"]
            )
            if count:
                answer[word(assignment)] = 2 * count
    return answer


def weighted(arms):
    intervals = [[(a, a), (b, b)] for a, b in arms]
    return Counter(
        word(r != l for r, l in signs) for signs in possible_signs(intervals, 0)
    )


def expected(data, width, n):
    return {s + "Z" * (n - width): k for s, k in truth(data).items()}


def check(data, q=None):
    width, pairs = compile_ring(data, q)
    assert weighted(pairs) == expected(data, width, len(pairs))


def table(p, vals):
    return {"width": p, "constraints": [{"columns": list(range(p)), "allowed": vals}]}


def examples():
    yield "notes", {"edges": [[0, 1, 0], [1, 4, 0], [4, 0, 0]]}, None
    yield (
        "overlap",
        {
            "edges": [
                [0, 1, 0],
                [1, 2, 0],
                [2, 0, 0],
                [2, 3, 0],
                [3, 1, 1],
                [0, 0, 1],
                [4, 5, 1],
                [4, 5, 0],
            ]
        },
        None,
    )
    yield (
        "yes",
        {
            "universe": [1, 2, 3, 4, 5, 6],
            "sets": [[1, 2, 3], [1, 2, 5], [1, 3, 4], [1, 5, 6], [2, 3, 4]],
        },
        None,
    )
    yield "no", {"universe": [0, 1, 2], "sets": [[0, 1], [1, 2], [0, 2]]}, None
    yield (
        "duplicates",
        {"universe": ["S", "T"], "sets": [["S"], ["S"], ["T"], [], ["S", "T"], []]},
        None,
    )
    yield "empty", {"universe": [], "sets": []}, None
    yield "triene", table(3, ["000", "011", "101", "110"]), None
    yield (
        "population",
        table(3, ["000", "000", "000", "011", "101", "101", "110"]),
        None,
    )
    yield (
        "common",
        {
            "width": 4,
            "constraints": [
                {"columns": [0, 1, 2], "allowed": ["000", "011", "101", "110"]},
                {"columns": [2, 3], "allowed": ["00", "11"]},
                {"columns": [0, 3], "allowed": ["01", "10"]},
            ],
        },
        None,
    )
    yield (
        "rectangle",
        table(
            4,
            [
                "0000",
                "1000",
                "0100",
                "0010",
                "0001",
                "1100",
                "1010",
                "1001",
                "0110",
                "0101",
                "0011",
                "1111",
            ],
        ),
        3,
    )
    yield (
        "dominoes",
        {
            "universe": list(range(8)),
            "sets": [[i] for i in range(8)] + [[i, i + 1] for i in range(7)],
        },
        None,
    )


def stress():
    # Thousands of repeated equations should still use two small sites.
    universe = list(range(14400))
    assert compile_ring(
        {"universe": universe, "sets": [universe, universe]}
    ) == compile_ring({"universe": [0], "sets": [[0], [0]]})
    rng = Random(813)
    for _ in range(100):
        n = rng.randrange(2, 6)
        values = [sorted(rng.sample(range(-12, 13), 2)) for _ in range(2 * n)]
        intervals = list(zip(values[::2], values[1::2], strict=True))
        drift = rng.randrange(10)
        direct = set()
        for signs in product(((1, 1), (1, -1), (-1, 1), (-1, -1)), repeat=n):
            lo, hi = total(
                oriented(x, s)
                for row, pair in zip(intervals, signs, strict=True)
                for x, s in zip(row, pair, strict=True)
            )
            if lo <= drift and hi >= -drift:
                direct.add(signs)
        result = list(possible_signs(intervals, drift))
        assert len(result) == len(direct) and set(result) == direct
    for _ in range(128):
        universe = list(range(rng.randrange(6)))
        rows = [
            [i for i in universe if rng.randrange(2)] for _ in range(rng.randrange(9))
        ]
        check({"universe": universe, "sets": rows})
        check(
            {
                "edges": [
                    [rng.randrange(5), rng.randrange(5), rng.randrange(2)]
                    for _ in range(rng.randrange(2, 9))
                ]
            }
        )
    for mask in range(256):
        data = table(
            3, ["".join(map(str, v)) for i, v in enumerate(bits(3)) if mask >> i & 1]
        )
        check(data)
        check(data, 2)
    for data in (
        table(0, []),
        table(0, [""]),
        table(0, ["", ""]),
        table(1, ["0", "1"]),
    ):
        check(data)
    for data, q in (
        (table(1, ["0", "0"]), 1),
        (table(1, ["3"]), None),
        (table(1, ["1"]), 0),
        ({"edges": [[1, 2, 0], [2, 3, True]]}, None),
        ({"universe": [1], "sets": [[2]]}, None),
    ):
        try:
            compile_ring(data, q)
        except ValueError:
            continue
        raise AssertionError("invalid instance accepted")


def save(folder, name, data):
    (folder / f"{name}.json").write_text(
        json.dumps(data, separators=(",", ":")) + "\n", encoding="ascii"
    )


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    folder = parser.parse_args().export
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
    stress()
    report = {}
    for label, data, q in examples():
        width, pairs = compile_ring(data, q)
        ref = expected(data, width, len(pairs))
        drawing = render(pairs)
        answer = candidates(drawing)
        counts = {w: len(options) for w, options in answer.items()}
        assert counts == ref
        for options in answer.values():
            for choice in options:
                assert (
                    sum(
                        a * r + b * l
                        for (a, b), (r, l) in zip(pairs, choice, strict=True)
                    )
                    == 0
                )
        report[label] = {
            "width": width,
            "columns": q,
            "sites": len(pairs),
            "words": len(counts),
            "signings": sum(counts.values()),
            "max_arm_bits": max(abs(x).bit_length() for row in pairs for x in row),
        }
        if folder:
            save(folder, label, data)
            save(folder, label + "-xy", drawing)
            save(folder, label + "-counts", counts)
    # Near the almost flat fourth step. Check enclosures without listing 4^108 lifts.
    for n in (7, 108, 115):
        pairs = [(1, -2)] * n
        projection = render(pairs)
        rows, drift = increments(projection)
        tau = projection["units_per_angstrom"] // (2 * 10**13)
        assert all(
            lo <= v * tau <= hi
            for row in rows
            for (lo, hi), v in zip(row, (1, -2), strict=True)
        )
        assert drift + sum(hi - lo for row in rows for lo, hi in row) < tau
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
