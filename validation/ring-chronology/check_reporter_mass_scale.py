"""Verify every supported mass pairing and signed isotope comparisons beside a ring return."""
import argparse
import csv
from itertools import product
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_isotope_order_reporter import build, build_carriers, from_smiles
from polycyclic_alkene_priority import read


def atom_text(z, mass):
    if z == 1:
        return f"[{mass or ''}H]"
    return f"[{mass}CH3]" if mass else "C"


def main(out):
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("subject", "A_mass", "B_mass", "mixed", "winner", "clockwise", "reporter"))
    # Blue Book P-92.3 example 1. The O-bearing spectator never occurs in
    # either of the two selected hydrogen ligands at the tetrahedral carbon.
    alcohol = from_smiles("C[C@@]([H])([2H])O")
    rdCIPLabeler.AssignCIPLabels(alcohol)
    assert alcohol.GetAtomWithIdx(1).GetProp("_CIPCode") == "R"
    assert build_carriers(alcohol, 1, (2, 3)).clockwise() == "S"
    assert build_carriers(alcohol, 1, (3, 2)).clockwise() == "R"
    # Explicit mass 1 or 12 is lighter than the respective natural atomic weight.
    for z, order in ((1, (1, 0, 2, 3)), (6, (12, 0, 13, 14))):
        for a, b in product(order, repeat=2):
            x, y = atom_text(z, a), atom_text(z, b)
            structures = [f"CC=C({x}){y}"]
            if z == 6:
                # The final carbon of each three-membered ring can encounter
                # both its entry atom as a duplicate and a genuine methyl child.
                structures.append(f"CC=C(C1CC1{x})C1CC1{y}")
            for smiles in structures:
                mol = from_smiles(smiles)
                axis = mol.GetBondBetweenAtoms(1, 2)
                ports = tuple(n.GetIdx() for n in mol.GetAtomWithIdx(2).GetNeighbors()
                              if n.GetIdx() != 1)
                axis.SetStereoAtoms(0, ports[0])
                axis.SetStereo(Chem.BondStereo.STEREOCIS)
                probe = build(mol, axis.GetIdx(), 2)
                picked = ("A" if order.index(a) > order.index(b) else "B") if a != b else "-"
                hand = {"A": "R", "B": "S", "-": None}[picked]
                assert probe.clockwise() == hand
                assert probe.no_mixed_child_row == ("1CC1" not in smiles or not (a or b))
                source = read(mol, bond_index=axis.GetIdx())
                assert source.ends[1].senior == {"A": ports[0], "B": ports[1], "-": None}[picked]
                actual = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(actual, bondsToLabel=[axis.GetIdx()])
                bond = actual.GetBondWithIdx(axis.GetIdx())
                assert (bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else None) == {
                    "A": "Z", "B": "E", "-": None}[picked]
                writer.writerow((smiles, a, b, not probe.no_mixed_child_row, picked, hand or "-",
                                 Chem.MolToSmiles(probe.molecule)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, required=True)
    args = parser.parse_args()
    with args.export.open("w", newline="") as out:
        main(out)
