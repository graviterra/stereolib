"""Compare local constitution-only certificates with fresh intact-molecule CIP assignments."""

import json
import random
import sys
from collections import Counter
from itertools import product
from pathlib import Path

from check_glucopyranose_tree_cip import network_molecule
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from local_ring_priority import CW, readings


def check(m):
    actual = Chem.Mol(m)
    for a in actual.GetAtoms():
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(actual)
    d = readings(m)
    assert d and all(d.values())
    explicit = Chem.AddHs(m)
    for i, row in d.items():
        assert row.letter == actual.GetAtomWithIdx(i).GetProp("_CIPCode")
        assert ((row.letter == "R") ^ row.witness.odd) == (
            explicit.GetAtomWithIdx(i).GetChiralTag() == CW
        )
    return {i: (row.radius, row.letter) for i, row in d.items()}


def main():
    print("RDKit", rdBase.rdkitVersion)
    source = ROOT / "docs/papers/ring-and-pendant-recovery/pubchem.json"
    rng = random.Random(7351)
    for row in json.loads(source.read_text()):
        m = Chem.MolFromSmiles(row["SMILES"])
        baseline = check(m)
        expected = {
            "(-)-borneol": 3,
            "cholestanol": 9,
            "sucrose": 9,
            "raffinose": 14,
            "stachyose": 19,
        }[row["compound"]]
        assert len(baseline) == expected
        for limit in range(1, max(r for r, _ in baseline.values()) + 1):
            prefix = readings(m, limit)
            assert {i for i, row in prefix.items() if row} == {
                i for i, (r, _) in baseline.items() if r <= limit
            }
        for i in baseline:
            x = Chem.Mol(m)
            x.GetAtomWithIdx(i).InvertChirality()
            assert check(x) == {
                j: (r, ("S" if s == "R" else "R") if i == j else s)
                for j, (r, s) in baseline.items()
            }
        order = list(range(m.GetNumAtoms()))
        rng.shuffle(order)
        ren = check(Chem.RenumberAtoms(m, order))
        assert {order[i]: rs for i, rs in ren.items()} == baseline
        print(
            row["compound"],
            "CID",
            row["CID"],
            "radius counts",
            sorted(Counter(r for r, _ in baseline.values()).items()),
        )
    stars = Counter()
    max_radius = [0] * 5
    for donor, mask in product((0, 2, 3, 4, 6), range(16)):
        edges = []
        n = 1
        if donor:
            edges.append((0, n, donor))
            n += 1
        for bit, slot in enumerate((2, 3, 4, 6)):
            if mask & (1 << bit):
                edges.append((n, 0, slot))
                n += 1
        m, ids = network_molecule(n, edges, [], [])
        observed = check(m)
        radii = [observed[ids[0, 6 - j]][0] for j in range(1, 6)]
        stars.update(radii)
        max_radius = list(map(max, zip(max_radius, radii, strict=True)))
    assert stars == {2: 176, 3: 176, 4: 48} and max_radius == [4, 2, 3, 3, 2]
    print(
        "80 residue environments,",
        sum(stars.values()),
        "sites",
        sorted(stars.items()),
        "max radii at C1 to C5:",
        max_radius,
    )
    for linear in (True, False):
        n = 127
        edges = [
            (i, i - 1 if linear else (i - 1) // 2, 4 if linear or i % 2 else 6)
            for i in range(1, n)
        ]
        flips = [(i, j) for i in range(n) for j in range(1, 6) if rng.randrange(2)]
        m, _ = network_molecule(n, edges, [], [])
        m2, _ = network_molecule(n, edges, flips, [])
        a, b = check(m), check(m2)
        assert len(a) == len(b) == 5 * n and max(r for r, _ in a.values()) == 4
        assert all(a[i][0] == b[i][0] for i in a)
        assert sum(a[i][1] != b[i][1] for i in a) == len(flips)
        print(
            ("linear" if linear else "branched"),
            n,
            "residues",
            len(a),
            "centres",
            sorted(Counter(r for r, _ in a.values()).items()),
            len(flips),
            "inversions",
        )
    tied = Chem.MolFromSmiles("F[C@H]1[C@H](F)[C@H](F)[C@H](F)[C@H](F)[C@H]1F")
    assert len(readings(tied)) == 6 and all(x is None for x in readings(tied).values())
    for bad in ("[13CH3][C@H](F)Cl", "C=C", "C.C", "[CH3]"):
        try:
            readings(Chem.MolFromSmiles(bad))
        except ValueError:
            continue
        raise AssertionError(bad)
    print("Uniform-ring abstention and four out-of-domain checks passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Replay requires Python assertions enabled")
    main()
