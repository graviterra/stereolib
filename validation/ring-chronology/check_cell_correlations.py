"""Check the mixed three-site alternative and the sharp eight-site example."""

import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cell_correlations import (
    banks,
    compare_cells,
    example_eight,
    flip,
    polyene,
    reverse,
)
from frame_orbit import action, analyze
from stereo_frame_key import molecular_key


def mixed(odd, even):
    def side(ch):
        return "/C=C" + ("/" if ch == "0" else "\\") + "F"

    start = "F/C=C" + ("/" if even[0] == "0" else "\\")
    values = []
    for i, bit in enumerate(odd):
        tag = "@" * (1 + (int(bit) ^ (i in (0, len(odd) - 1))))
        end = (
            "1"
            if i == 0
            else "1" + side(even[i])
            if i == len(odd) - 1
            else "(" + side(even[i]) + ")"
        )
        values.append("[C" + tag + "H]" + end)
    return start + "".join(values)


def raw(words, positions):
    n = len(words[0])
    return Fraction(
        sum(
            prod(1 - 2 * int(words[j][(t + i) % n]) for j, i in positions)
            for t in range(n)
        ),
        n,
    )


def read_mixed(text):
    mol = Chem.MolFromSmiles(text, sanitize=False)
    Chem.SanitizeMol(mol)
    Chem.SetBondStereoFromDirections(mol)
    cycle = [a.GetIdx() for a in mol.GetAtoms() if a.IsInRing()]
    odd = even = ""
    for i, j in enumerate(cycle):
        atom = mol.GetAtomWithIdx(j)
        nbr = [a.GetIdx() for a in atom.GetNeighbors()]
        side = next(k for k in nbr if k not in cycle)
        p = [nbr.index(k) for k in (cycle[i - 1], side, cycle[(i + 1) % len(cycle)])]
        swaps = sum(x > y for h, x in enumerate(p) for y in p[h + 1 :])
        tag = atom.GetChiralTag()
        assert tag in (
            Chem.ChiralType.CHI_TETRAHEDRAL_CW,
            Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
        )
        odd += str((swaps + int(tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW)) % 2)
        bond = next(
            b
            for b in mol.GetAtomWithIdx(side).GetBonds()
            if b.GetBondType() == Chem.BondType.DOUBLE
        )
        assert j in bond.GetStereoAtoms()
        even += {Chem.BondStereo.STEREOTRANS: "0", Chem.BondStereo.STEREOCIS: "1"}[
            bond.GetStereo()
        ]
    return [odd, even]


def mixed_tests():
    rng = Random(6310)
    count = read = 0
    for n in range(3, 10):
        data = (
            range(1 << (2 * n))
            if n <= 5
            else [rng.getrandbits(2 * n) for _ in range(36)]
        )
        for x in data:
            w = format(x, f"0{2 * n}b")
            a, b = w[:n], w[n:]
            test = [a, b]
            mirror = [flip(a), b]
            cannot_rotate = all(
                [a[i:] + a[:i], b[i:] + b[:i]] != mirror for i in range(n)
            )
            short = any(
                raw(test, S)
                for k in range(1, 4)
                for S in combinations(product(range(2), range(n)), k)
                if sum(j == 0 for j, _ in S) % 2
            )
            assert cannot_rotate == short
            count += 1
            s, t = mixed(a, b), mixed(*mirror)
            assert read_mixed(s) == test and read_mixed(t) == mirror
            report = compare_cells(test, mirror, [0])
            ks, kt = (molecular_key(u, stated_tetrahedra=True) for u in (s, t))
            try:
                assert ks == molecular_key(s) and kt == molecular_key(t)
            except ValueError as e:
                if "atom stereo annotation was discarded" not in str(e):
                    raise
            else:
                read += 1
            assert report["equivalent"] == (ks == kt)
            result = analyze(action(s, stated_tetrahedra=True))
            assert result["kinds"] == {"DB": n, "TH": n}
            assert result["first_odd_moment"] == report["first_difference"]
            assert result["mirror_matches"] == report["equivalent"]
            if not result["mirror_matches"]:
                assert result["first_odd_moment"] <= 7
    assert read > 0
    print(
        "Mixed rotation and raw tag tests",
        count,
        "standard TH/DB frame comparisons",
        read,
        "additional comparisons with stated tetrahedra",
        count - read,
    )


def read_polyene(s):
    m = Chem.MolFromSmiles(s, sanitize=False)
    Chem.SanitizeMol(m)
    Chem.SetBondStereoFromDirections(m)
    assert m.GetNumAtoms() == m.GetNumBonds() == 13860
    assert len(Chem.GetMolFrags(m)) == 1
    assert sum(a.IsInRing() for a in m.GetAtoms()) == 2520
    columns = []
    for i in range(0, m.GetNumAtoms(), 11):
        for u, v in ((i, i + 10), (i + 10, (i + 11) % m.GetNumAtoms())):
            assert m.GetBondBetweenAtoms(u, v).GetBondType() == Chem.BondType.SINGLE
        assert m.GetAtomWithIdx(i + 9).GetAtomicNum() == 9
        group = []
        for k in range(9):
            bond = m.GetBondBetweenAtoms(i + k, i + k + 1)
            if k % 2 == 0:
                assert bond.GetBondType() == Chem.BondType.SINGLE
                continue
            assert bond.GetBondType() == Chem.BondType.DOUBLE
            assert list(bond.GetStereoAtoms()) == [i + k - 1, i + k + 2]
            group.append(
                {Chem.BondStereo.STEREOTRANS: "0", Chem.BondStereo.STEREOCIS: "1"}[
                    bond.GetStereo()
                ]
            )
        columns.append(group)
    return ["".join(w) for w in zip(*columns, strict=True)]


def eight(root):
    for pair, values in zip(banks(), [["-2/7", "2/7"], ["1/5", "-7/45"]], strict=True):
        rev = list(map(reverse, pair))
        report = compare_cells(pair, rev, cyclic=True)
        assert report["first_difference"] == 4 and report["values"] == values
        for k in range(1, 4):
            # Translation lets one factor occupy offset zero.
            for j in range(2):
                for rest in combinations(product(range(2), range(len(pair[0]))), k - 1):
                    p = [(j, 0), *rest]
                    assert raw(pair, p) == raw(rev, p)
        print("Local periods", len(pair[0]), report["positions"], report["values"])
    loaded = []
    for name, words in zip(("left", "right"), example_eight(), strict=True):
        folder = root / "chemistry" / "eight"
        assert words == json.loads((folder / (name + ".json")).read_text())
        s = (folder / (name + ".smi")).read_text().strip()
        assert polyene(words) == s
        m = read_polyene(s)
        assert words == m
        loaded.append(m)
    report = compare_cells(*loaded)
    assert report["first_difference"] == 8
    assert report["values"] == ["-16/315", "16/315"]
    for x, expected in zip(loaded, report["values"], strict=True):
        a, b = (
            raw(x, report["positions"]),
            raw(list(map(reverse, x)), report["positions"]),
        )
        assert (a + b) / 2 == Fraction(expected)
    assert json.loads(json.dumps(report)) == json.loads(
        (root / "reports" / "eight.json").read_text()
    )
    print(
        "Two records, 5040 double bonds each",
        report["values"],
        "order 8 energy",
        report["squared_distances"][8],
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("root", type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error("enable assertions")
    print("RDKit", rdBase.rdkitVersion)
    mixed_tests()
    eight(args.root)
