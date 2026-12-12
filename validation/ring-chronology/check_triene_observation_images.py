"""Check the common-witness operation directly on 20 stereochemical coordinate records.

Read the SDF from check_projected_alkene_network.py --sdf FILE.
"""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_projected_alkene_network import DOUBLE_STARTS, H, triene_projection


def check(path):
    poses = []
    projection = triene_projection()
    for mol in Chem.SDMolSupplier(str(path)):
        assert mol is not None
        Chem.RemoveStereochemistry(mol)
        conf = mol.GetConformer()
        assert (mol.GetNumAtoms(), mol.GetNumBonds()) == (12, 12)
        positions = [conf.GetAtomPosition(i) for i in range(12)]
        levels = [round(p.z / H) for p in positions]
        assert levels[0] == 0
        for i, (p, (x, y)) in enumerate(zip(positions, projection)):
            assert max(abs(p.x-x), abs(p.y-y), abs(p.z-levels[i]*H)) <= 0.000051
            assert mol.GetAtomWithIdx(i).GetAtomicNum() == 6
            j = (i+1) % 12
            order = Chem.BondType.DOUBLE if i in DOUBLE_STARTS else Chem.BondType.SINGLE
            assert mol.GetBondBetweenAtoms(i, j).GetBondType() == order
            assert abs(levels[i] - levels[j]) == int(i % 2 == 0)
        Chem.AssignStereochemistryFrom3D(mol)
        rdCIPLabeler.AssignCIPLabels(mol)
        word = "".join(mol.GetBondBetweenAtoms(i, i + 1).GetProp("_CIPCode") for i in DOUBLE_STARTS)
        heights = tuple(levels)
        poses.append((word, heights))

    counts = Counter(w for w, _ in poses)
    assert counts == {"ZZZ": 8, "EEZ": 4, "EZE": 4, "ZEE": 4}
    assert len(set(poses)) == 20
    # A single registered lab frame is shared by both depth measurements.
    left = {(w, h) for w, h in poses if h[0] > h[1]}
    right = {(w, h) for w, h in poses if h[3] < h[2]}

    def report(observations):
        return {w for w, _ in observations}

    assert len(left) == len(right) == 10
    assert report(left) == report(right) == set(counts)
    assert len(left & right) == 4
    assert report(left & right) == {"EEZ", "EZE"}
    print("20 registered poses; each depth reading admits all four words; "
          "the shared reading admits EEZ and EZE on four poses.")

    # A descriptor plus one binary shoulder observation on each chosen core
    # names a cell of the finite observation partition.
    expected_cells = (4, 8, 14, 20)
    for r, expected in enumerate(expected_cells):
        for axes in combinations(range(3), r):
            cells = {(w, tuple(h[4*j] > h[4*j+1] for j in axes)) for w, h in poses}
            assert len(cells) == expected
    print("Word plus 0/1/2/3 shoulder readings distinguishes 4/8/14/20 cells, for every site choice.")

    # Quantify every independent group-flip model, allowing some sites to stay fixed.
    words = set(range(8))
    even = {v for v in words if v.bit_count() % 2 == 0}
    supports = set()
    for k in range(4):
        for masks in combinations(range(1, 8), k):
            if any(a & b for a, b in combinations(masks, 2)):
                continue
            for base in words:
                allowed = {base}
                for mask in masks:
                    allowed |= {w ^ mask for w in allowed}
                supports.add(frozenset(allowed))
    assert frozenset(even) not in supports
    assert {0, 3, 5, 3 ^ 5} == even  # allowing overlapping masks would suffice
    print(f"{len(supports)} distinct indexed supports from disjoint flip groups; "
          "none equals even parity. Two overlapping pair flips generate it.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdf", type=Path)
    check(parser.parse_args().sdf)
