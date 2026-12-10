"""Compare marked physical cactus types with independent explicit-H atomic-number trees."""
import argparse
import csv
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from cactus_port_equivalence import cactus_exchange
from alkene_rule1a_reporter import compare_carriers
from alkene_isotope_order_reporter import build_carriers


def plain_tree(m, path):
    atom = m.GetAtomWithIdx(path[-1])
    children = []
    for other in atom.GetNeighbors():
        i = other.GetIdx()
        if i == path[-2]:
            continue
        children.append((other.GetAtomicNum(), ()) if i in path else plain_tree(m, (*path, i)))
    return atom.GetAtomicNum(), tuple(sorted(children))


def run(out):
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("arm_A", "arm_B", "exchange", "intact_CIP", "full_SMILES"))
    # Enter a 4-cycle that meets two additional cycles at hexavalent sulfur.
    triple = "C1CS23(CC2)(CC3)C1"
    variants = (
        ("CF", "CCl"), ("CBr", "CI"), ("C1B(C)CC1", "C1B(F)CC1"),
        ("C1[SiH2]CC1", "C1CCC1"), ("C1P(C)CC1", "C1P(F)CC1"),
        ("C1P(F)(Cl)(Br)CC1", "C1P(F)(Cl)(I)CC1"),
        ("C1SCC1", "C1OCC1"),
        ("C1S(F)(Cl)CC1", "C1S(F)(Br)CC1"),
        (triple, "C1CS23(CC2)(CCC3)C1"),
        (triple, "C1CS23(CCC2)(CC3)C1"),
        # Same two unequal additional cycles written in opposite orders.
        ("C1CS23(CC2)(CCC3)C1", "C1CS23(CCC2)(CC3)C1"),
    )
    for a, b in variants:
        for lhs, rhs in ((a, a), (a, b), (b, a)):
            smiles = "F[C@](Cl)(" + lhs + ")" + rhs
            mol = Chem.MolFromSmiles(smiles)
            assert mol is not None
            m = Chem.AddHs(mol)
            ports = tuple(n.GetIdx() for n in m.GetAtomWithIdx(1).GetNeighbors())[2:]
            want = plain_tree(m, (1, ports[0])) == plain_tree(m, (1, ports[1]))
            assert cactus_exchange(mol, 1, ports) is want
            root = mol.GetAtomWithIdx(1)
            if root.HasProp("_CIPCode"):
                root.ClearProp("_CIPCode")
            rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[1])
            hand = root.GetProp("_CIPCode") if root.HasProp("_CIPCode") else ""
            assert (hand == "") == want
            writer.writerow((lhs, rhs, want, hand, smiles))
    # In the carbon-only tree, the end of a pentyl group and a duplicate
    # carbon are both terminal. The explicit-H rule first differs in sphere VII.
    boundary = Chem.MolFromSmiles("C1(C2CCCC2)C(CCCCC)CCCC1")
    assert plain_tree(boundary, (0, 1)) == plain_tree(boundary, (0, 6))
    assert cactus_exchange(boundary, 0, (1, 6)) is False
    exact = compare_carriers(boundary, 0, (1, 6))
    assert (exact.status, exact.sphere, exact.senior) == ("strict", 7, 6)
    for smiles in ("FC(Cl)(C1=CCC1)C1CCC1", "FC(Cl)(C12CC1C2)CC",
                   "FC(Cl)([NH3+])CC", "FC(Cl)([CH2])CC"):
        mol = Chem.MolFromSmiles(smiles)
        pair = tuple(n.GetIdx() for n in mol.GetAtomWithIdx(1).GetNeighbors())[2:]
        assert cactus_exchange(mol, 1, pair) is None
    for mol, ports in ((Chem.MolFromSmarts("C(-[#6;D9])(-C)"), (1, 2)),
                       (Chem.MolFromSmiles("C(CC)CC |LN:1:1.2|"), (1, 3))):
        assert cactus_exchange(mol, 0, ports) is None
        for reader in (compare_carriers, build_carriers):
            try:
                reader(mol, 0, ports)
            except ValueError:
                continue
            raise AssertionError(f"Query admitted by {reader.__name__}")
    print(f"{3 * len(variants)} element-labelled cactus comparisons and four excluded controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", required=True, type=Path)
    args = parser.parse_args()
    with args.export.open("w", newline="") as out:
        run(out)
