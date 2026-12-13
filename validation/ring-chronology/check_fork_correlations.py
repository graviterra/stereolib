"""Check tree correlation orders by direct daughter swaps and molecular keys."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from fork_correlations import compare_trees, mirror, parity_word, smiles, walsh
from frame_orbit import action, analyze
from stereo_frame_key import molecular_key


def registrations(s):
    if len(s) == 1:
        return [(1 - 2 * int(s),)]
    left, right = registrations(s[: len(s) // 2]), registrations(s[len(s) // 2 :])
    return [v for a in left for b in right for v in ((1, *a, *b), (-1, *b, *a))]


def score(words, positions):
    return sum(prod(w[i] for i in positions) for w in words)


def direct(s, t):
    a, b = registrations(s), registrations(t)
    report = compare_trees(s, t)
    for k, x in report["squared_distances"].items():
        total = sum(
            (score(a, S) - score(b, S)) ** 2 for S in combinations(range(len(a[0])), k)
        )
        assert total == Fraction(x) * len(a) ** 2


def key(s):
    return molecular_key(s, stated_tetrahedra=True)


def tests():
    rng = Random(663)
    for h in range(4):
        n = 1 << h
        ws = list(map("".join, product("01", repeat=n)))
        identities = set()
        orders = Counter()
        for w in ws:
            a = registrations(w)
            assert len(set(a)) == 1 << (n - 1)
            for mask, expected in enumerate(walsh(w)):
                selected = [i for i in range(h) if mask >> (h - 1 - i) & 1] + [h]
                assert score(a, selected) * n == len(a) * expected
            s = smiles(w)
            identities.add(key(s))
            assert key(smiles(w, reflected=True)) == key(smiles(mirror(w)))
            result = compare_trees(w, mirror(w))
            graph = analyze(action(s, stated_tetrahedra=True))
            assert graph["orientations"] == len(a)
            assert graph["first_odd_moment"] == result["first_difference"]
        assert len(identities) == len(ws)
        for x, y in combinations(ws, 2):
            k = compare_trees(x, y)["first_difference"]
            orders[k] += 1
            if k == h + 1:
                assert {x, y} == {
                    parity_word(h),
                    parity_word(h).translate(str.maketrans("01", "10")),
                }
        assert orders[h + 1] == 1
        for x, y in (
            product(ws, repeat=2) if h < 3 else [rng.choices(ws, k=2) for _ in range(6)]
        ):
            direct(x, y)
        print(
            "Height",
            h,
            "classes",
            len(identities),
            "pair orders",
            sorted(orders.items()),
        )
    for h in range(8):
        for mask in range(1 << h):
            w = parity_word(h, mask)
            t = w.translate(str.maketrans("01", "10"))
            a = compare_trees(w, t)
            k = mask.bit_count() + 1
            assert a["first_difference"] == k
            assert a["squared_distances"][k] == str(4 << h)
            assert mirror(w) == (t if k % 2 else w)
    x, y = "00010110", "01000011"
    a = compare_trees(x, y)
    direct(x, y)
    assert (a["first_difference"], a["first_single_leaf_order"]) == (2, 3)
    print("Two-leaf separation", a["squared_distances"])


def large(root):
    w = parity_word(10)
    answer = compare_trees(w, mirror(w))
    assert json.loads(json.dumps(answer)) == json.loads(
        (root / "reports" / "fork-10.json").read_text()
    )
    assert (
        answer["first_difference"] == 11 and answer["squared_distances"][11] == "4096"
    )
    for ring in (False, True):
        name = "fork-10" if ring else "fork-10-br"
        folder = root / "chemistry" / name
        keys = []
        for label, pattern, rev in (
            ("left", w, False),
            ("right", mirror(w), False),
            ("mirror", w, True),
        ):
            text = (folder / (label + ".smi")).read_text().strip()
            assert text == smiles(pattern, ring, rev)
            key = molecular_key(text)
            assert len(json.loads(key)[-1]) == 2047
            keys.append(key)
        assert keys[0] != keys[1] == keys[2]
        print(name, "2047 sites, distinct mirrors, order 11, energy 4096")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error("enable assertions")
    print("RDKit", rdBase.rdkitVersion)
    tests()
    large(args.root)
