"""Audit free methyl rotations, local tables and strict placements. Standard Python."""

import argparse
import json
import sys
from fractions import Fraction
from itertools import product
from math import atan, cos, dist, sin, sqrt
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import diamond_fit as fit
import diamond_free as free
import diamond_geometry as g
import diamond_rotor as rotor
from diamond_cycle import STEPS
from diamond_logic import methyl_ring


def verify_grid():
    # Check lengths, tetrahedral angles, and the continuous error budget.
    assert 8 * 109**2 < 27 * 60**2
    for k, u in enumerate(STEPS):
        for m in rotor.GRID:
            den, hs = rotor.group((0, 0, 0), k, m)
            for v in hs:
                assert sum(c * c for c in v) == 3 * (109 * den) ** 2
                assert sum(a * b for a, b in zip(u, v, strict=True)) == -109 * den
                for w in hs:
                    if v != w:
                        assert sum(a * b for a, b in zip(v, w, strict=True)) == -(
                            (109 * den) ** 2
                        )
    report = rotor.certificate()
    assert [row["grid_tuples"] for row in report["grid"]] == [1681] * 4 + [68921]
    table = free.clearance_table()
    assert {k: v["tests"] for k, v in table.items()} == {
        "methyl": 72,
        "contact": 12,
        "other": 78,
    }
    assert all(Fraction(z["min_scaled"]) > 3 * 195**2 for z in table.values())
    return {"shared": report, "constructive": table}


def float_audit(adj, r):
    pts = r["coordinates"]
    assert g.ports(pts) == list(map(sorted, adj))
    assert r["word"] == g.signs(pts, adj)
    h = []
    for i, x in enumerate(pts):
        o = [z * 154 / sqrt(3) for z in g.xyz(x)]
        m = r["methyl_phase"][i]
        for y in g.neighbors(x):
            if y in pts:
                continue
            delta = [(b - a) / sqrt(3) for a, b in zip(g.xyz(x), g.xyz(y), strict=True)]
            if m:
                z = pts[adj[i][0]]
                axis = [
                    (b - a) / sqrt(3) for a, b in zip(g.xyz(x), g.xyz(z), strict=True)
                ]
                t = 2 * atan(sqrt(3) * m / 60)
                delta = [
                    v * cos(t) + sin(t) * w - (1 - cos(t)) * k / 3
                    for v, w, k in zip(
                        delta, rotor.cross(axis, delta), axis, strict=True
                    )
                ]
            h.append((i, [a + 109 * b for a, b in zip(o, delta, strict=True)]))
    d = min((dist(p, q) for i, p in h for j, q in h if i < j), default=None)
    if d is None:
        assert r["min_pm"] is None
    else:
        assert d > 195 and abs(d - r["min_pm"]) < 1e-9


def brute(adj):
    """Enumerate unshared placements, then test both exact phases per methyl."""
    out = set()
    for pts in fit.embeddings(fit.placements(adj, mode="unshared")):
        word = g.signs(pts, adj)
        if word in out:
            continue
        choices = [(-15, 15) if len(row) == 1 else (0,) for row in adj]
        for phases in product(*choices):
            d = free.measure(adj, pts, phases)
            if d is None or d > g.GAUCHE:
                out.add(word)
                break
    return out


def compare(adj):
    good = brute(adj)
    tests = 0
    for s in product(*[("-" if len(row) < 3 else "01") for row in adj]):
        word = "".join(s)
        res = free.solve(adj, word)
        assert res["consistent"] == (word in good), (adj, word, good, res)
        if res["consistent"]:
            assert res["word"] == word
            float_audit(adj, res)
        tests += 1
    assert set(free.all_words(adj)["words"]) == good
    pattern = "".join(
        "-" if len(row) < 3 else ("0" if i % 2 else "?") for i, row in enumerate(adj)
    )
    assert set(free.all_words(adj, pattern)["words"]) == {
        w for w in good if all(a in ("?", b) for a, b in zip(pattern, w, strict=True))
    }
    return tests


def sharp_examples():
    cases = {}
    for w, r, hands, leaves in [((0, 2, 2, 2), 1, 16, 6), ((0, 5, 5, 5), 7, 2, 12)]:
        points = list(g.box(w, r))
        core = set(points)
        new = [
            x
            for p in points
            for k, x in enumerate(g.neighbors(p))
            if x not in core and len(free.face_contacts(p, k, core)) <= 1
        ]
        adj = g.ports(points + new)
        assert len(new) == sum(len(row) == 1 for row in adj) == leaves
        got = free.all_words(adj)
        assert len(got["words"]) == hands
        for word in got["words"]:
            witness = free.solve(adj, word)
            assert witness["consistent"] and witness["word"] == word
            float_audit(adj, witness)
        cases[f"C{len(adj)}"] = {"adjacency": adj, "leaves": leaves, **got}
    # Five-site path core with two inner, singly methylated vertices.
    adj = [[1, 5], [0, 2, 6], [1, 3], [2, 4, 7], [3, 8], [0], [1], [3], [4]]
    assert len(free.all_words(adj)["words"]) == 2
    compare(adj)
    for n in range(5, 11):
        for copies in (1, 2):
            path = [[k for k in (i - 1, i + 1) if 0 <= k < n] for i in range(n)]
            for i in [0, n - 1] * copies + [1, n - 2]:
                path[i].append(len(path))
                path.append([i])
            variables = [i for i, row in enumerate(path) if len(row) >= 3]
            got = free.all_words(path)["words"]
            expected = []
            for values in product("01", repeat=len(variables)):
                chars = ["-"] * len(path)
                for i, x in zip(variables, values, strict=True):
                    chars[i] = x
                word = "".join(chars)
                if free.solve(path, word)["consistent"]:
                    expected.append(word)
            assert got == expected and len(got) == 2 ** (len(variables) - (n == 5))
    return cases


def run():
    data = verify_grid()
    data["sharp"] = sharp_examples()
    rng = Random(171717)
    tests = 0
    for n in range(1, 8):
        for _ in range(8):
            adj = [[] for _ in range(n)]
            for i in range(1, n):
                j = rng.choice([v for v in range(i) if len(adj[v]) < 4])
                adj[i].append(j)
                adj[j].append(i)
            for row in adj:
                rng.shuffle(row)
            tests += compare(adj)
    for mask in range(64):
        tests += compare(methyl_ring(6, [i for i in range(6) if mask >> i & 1]))
    data["brute_sign_tests"] = tests
    adj = methyl_ring(6, range(4))
    possible = [
        w
        for w in fit.solve(adj, mode="unshared")["words"]
        if free.solve(adj, w)["consistent"]
    ]
    assert possible == ["0101------", "1010------"]
    data["strict_tetramethyl"] = possible
    for w in ((0, 1, 2, 3), (0, 3, 4, 5), (1, 2, 3, 4)):
        pts = list(g.box(w, 2 if max(w) == 3 else max(w)))
        adj = g.ports(pts)
        actual = free.solve(adj, g.signs(pts, adj))
        assert actual["consistent"]
        float_audit(adj, actual)
    for name in ("123", "1231"):
        assert not free.solve(g.ports(sorted(g.cages(g.cell_path(name)))))["consistent"]
    return data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.parse_args()
    if not __debug__:
        p.error("enable assertions")
    print(json.dumps(run(), indent=2))


if __name__ == "__main__":
    main()
