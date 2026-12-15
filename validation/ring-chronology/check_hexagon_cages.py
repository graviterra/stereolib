#!/usr/bin/env python3
"""Exact controls for hexagon propagation, local contacts and graph identification."""

import argparse
import json
import sys
from fractions import Fraction as F
from itertools import pairwise, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import hexagon_cages as hc

BASE = "AXB AUCVB AWDYB"
# Extra paths, embedded labelled SO(3) orbits before contacts, number of
# boat rings after contacts (None for an empty screened space).
CASES = {
    "bicyclo222": ("XAUC XBVC XMNC", 2, 3),
    "bicyclo331": (BASE, 8, None),
    "adamantane": (BASE + " CRD", 2, 0),
    "mixed11": (BASE + " XMNC", 4, 3),
    "iceane": (BASE + " DR UPRQV", 2, None),
    "dibarrelane": (BASE + " XMNC XPQD", 2, 6),
    "mixed14": (BASE + " XMNC DR UPRQV", 2, None),
    "bridged18": (BASE + " XMNC DR UPRQV WKLP YSTQ", 2, 9),
}


def paths(text, shuffle=None):
    names = sorted(set(text) - {" "})
    if shuffle is not None:
        shuffle.shuffle(names)
    edges = [
        [names.index(i), names.index(j)]
        for path in text.split()
        for i, j in pairwise(path)
    ]
    return {"n": len(names), "edges": edges}


def registry():
    # Carbon occurrences in the connectivity SMILES returned for CID 14980261.
    spelling = "MNCUPLKWAXBVQRDYST"
    labels = "C1CC2C3C4CCC5C3C1C6C2C7C4C5C6CC7"
    links = list(pairwise(spelling))
    open_edges = {}
    count = 0
    for symbol in labels:
        if symbol == "C":
            count += 1
        elif symbol in open_edges:
            links.append((open_edges.pop(symbol), spelling[count - 1]))
        else:
            open_edges[symbol] = spelling[count - 1]
    assert not open_edges and count == len(spelling) == len(set(spelling)) == 18
    reference = CASES["bridged18"][0].split()
    assert {frozenset(e) for e in links} == {
        frozenset(e) for path in reference for e in pairwise(path)
    }
    return {"CID": 14980261, "SMILES": labels, "order": spelling, "edges": len(links)}


def contact_rows():
    # Coefficients in unit tetrahedron a,b,c,d. Gram = (4I-J)/3.
    def square(v):
        return (4 * sum(t * t for t in v) - sum(v) ** 2) / F(3)

    expected = {
        "chair": [5400, 2025, 2025, 0],
        "flagpole": [33856, 30361, 30361, 23716],
        "mixed": [35656, 30361, 30361, 23716],
        "double": [F(996872, 27), F(924467, 27), F(924467, 27), F(758912, 27)],
    }
    for u, v in product(map(F, (109, 154)), repeat=2):
        for key, vec in {
            "chair": (0, 0, 154 - v, u - 154),
            "flagpole": (0, 0, F(770, 3) - 2 * v / 3, u - v),
            "mixed": (154, 0, 154 + 2 * u / 3 - v, u - 154),
            "double": (0, 0, 154 + 2 * u / 3 - v, -154 - 2 * v / 3 + u),
        }.items():
            idx = 2 * (u == 154) + (v == 154)
            assert square(vec) == expected[key][idx]
    return {k: list(map(str, v)) for k, v in expected.items()}


def nonane():
    a, b, c, d = hc.FRAME
    x = hc.add(a, b)
    g, _ = hc.graph(paths(BASE))
    result = []
    for i, j in product((0, 1), repeat=2):
        p = {
            "A": a,
            "B": b,
            "X": x,
            "U": hc.add(a, c),
            "V": hc.add(b, c),
            "W": hc.add(a, d),
            "Y": hc.add(b, d),
            "C": hc.add(x, hc.mul(F(5, 3), c)) if i else c,
            "D": hc.add(x, hc.mul(F(5, 3), d)) if j else d,
        }
        positions = dict(enumerate(p[k] for k in sorted(p)))
        hc.check_embedding(g, positions)
        _, mins, _, _ = hc.measure(g, positions)
        r = hc.sub(p["C"], p["D"])
        result.append(
            {
                "boats": [i, j],
                "CD2": str(hc.dot(r, r) / 3),
                "pm2": {k: str(v[0]) for k, v in mins.items()},
            }
        )
    assert [row["CD2"] for row in result] == ["8/3", "16/3", "16/3", "200/27"]
    assert [row["pm2"]["HH"] for row in result] == ["5400", "33856", "33856", "33856"]
    assert all(
        F(row["pm2"]["CC"]) > 154**2 and F(row["pm2"]["CH"]) > 30361
        for row in result[1:]
    )
    return result


def strip(n, close=0):
    edges = [[3 * i + j, 3 * i + j + 1] for i in range(n) for j in (0, 1)]
    edges.extend([3 * i + j, 3 * i + 3 + j] for i in range(n - 1) for j in (0, 2))
    if close:
        edges.extend([3 * n - 3 + j, j if close == 1 else 2 - j] for j in (0, 2))
    return {"n": 3 * n, "edges": edges}


def strips():
    counts = {}
    for n, expected in enumerate((8, 16, 30, 54, 88, 146), 3):
        counts[n] = hc.solve(strip(n), bare=True)["labelled_orbits_SO3"]
        assert counts[n] == expected
        if n >= 6:
            for closure in (1, 2):
                assert hc.solve(strip(n, closure), bare=True)["status"] == "no"
    return counts


def five_hands():
    # Sorted neighbours at A_i are previous, X, next.
    data = strip(7)
    request = [[3 * i, s] for i, s in enumerate((1, -1, -1, -1, 1), 1)]
    counts = []
    for omit in range(6):
        selected = [row for i, row in enumerate(request, 1) if i != omit]
        counts.append(
            hc.solve(dict(data, hands=selected), bare=True)["labelled_orbits_SO3"]
        )
    assert counts == [0, 2, 4, 4, 4, 2]
    return dict(data, hands=request), counts


def hand_tests(data, res):
    hands = res["hands"]
    assert len(hands) >= 2
    for sign in (1, -1):
        assignment = [[i, sign * h] for i, h in hands]
        got = hc.solve(dict(data, hands=assignment))
        assert got["hands"] == assignment and got["labelled_orbits_SO3"] == 1
        assignment[0][1] *= -1
        assert hc.solve(dict(data, hands=assignment))["status"] == "no"


def negative_tests():
    for data in [
        {"n": 1, "edges": [[0, 0]]},
        {"n": 2, "edges": [[0, 1], [1, 0]]},
        {"n": 2, "edges": [[0, 1]], "hands": [[1, 1]]},
        {"n": 2, "edges": [[0, True]]},
    ]:
        try:
            hc.solve(data)
        except ValueError:
            continue
        raise AssertionError(data)
    assert hc.solve(paths("ABCDEFGA"))["status"] == "outside"
    assert hc.solve(paths("ABCDEA"))["status"] == "no"
    for x, y in [
        ((0, 1, 0), (0, -1, 0)),
        ((0, 0, 0), (2, 0, 0)),
        ((0, 0, 0), (0, 1, 0)),
    ]:
        p = dict(enumerate([(-1, 0, 0), (1, 0, 0), x, y]))
        try:
            hc.check_embedding(({1}, {0}, {3}, {2}), p)
        except hc.Impossible:
            continue
        raise AssertionError("crossing missed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("Requires enabled assertions")
    if args.examples:
        args.examples.mkdir(parents=True, exist_ok=True)
    negative_tests()
    small, omits = five_hands()
    if args.examples:
        (args.examples / "five-hands.json").write_text(
            json.dumps(small, indent=2) + "\n"
        )
    rng = Random(2179)
    results = {}
    for key, (text, count, boats) in CASES.items():
        data = paths(text)
        res = hc.solve(data)
        bare = hc.solve(data, bare=True)
        assert bare["labelled_orbits_SO3"] == count
        assert res["status"] == ("yes" if boats is not None else "no")
        if boats is not None:
            assert res["boats"] == boats
            hand_tests(data, res)
        for _ in range(12):
            other = paths(text, rng)
            assert hc.solve(other)["status"] == res["status"]
            assert hc.solve(other, bare=True)["labelled_orbits_SO3"] == count
        if args.examples:
            for suffix, payload in (("", data), ("-solution", res), ("-carbon", bare)):
                (args.examples / f"{key}{suffix}.json").write_text(
                    json.dumps(payload, indent=2) + "\n"
                )
        results[key] = {k: v for k, v in res.items() if k not in ("C", "H", "hands")}
        results[key]["bare_SO3"] = count
    assert results["dibarrelane"]["min_pm2"]["HH"] == "996872/27"
    assert results["bridged18"]["min_pm2"]["HH"] == "462400/9"
    print(
        json.dumps(
            {
                "registry": registry(),
                "cases": results,
                "contact_rows": contact_rows(),
                "nonane": nonane(),
                "relabelings": 12 * len(CASES),
                "open_strip_SO3": strips(),
                "five_hands_all_then_omit_one": omits,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
