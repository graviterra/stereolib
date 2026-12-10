"""Compare neutral localized bond-shift pairs with complete fresh-root reporters.

The 1,4- and 1,6-dimethylcyclooctatetraenes are reported valence isomers
(Anderson and Kirsch, DOI 10.1039/P29900000885). All attached reporters and
the twelve-membered hydrocarbon and aza examples are computational structures.
"""
import csv
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_isotope_order_reporter import build_carriers
from alkene_rule1a_reporter import compare_carriers


def ring(size, phase, methyl_sites, *, elevated=None, nitrogen=None):
    """Alternate bonds on a ring. Nitrogen may be one site or a collection of sites."""
    rw = Chem.RWMol()
    nitrogen_sites = (nitrogen,) if isinstance(nitrogen, int) else nitrogen or ()
    for i in range(size):
        rw.AddAtom(Chem.Atom(7 if i in nitrogen_sites else 6))
    orders = (Chem.BondType.SINGLE, Chem.BondType.DOUBLE, Chem.BondType.TRIPLE)
    for i in range(size):
        excess = int(i % 2 == phase) + int(i == elevated)
        rw.AddBond(i, (i + 1) % size, orders[excess])
    for i in methyl_sites:
        rw.AddBond(i, rw.AddAtom(Chem.Atom(6)), Chem.BondType.SINGLE)
    mol = rw.GetMol()
    Chem.SanitizeMol(mol)
    assert not any(a.GetIsAromatic() or a.GetNumRadicalElectrons()
                   or a.GetFormalCharge() for a in mol.GetAtoms())
    return mol


def element_sums(mol):
    """Extra terminal copies per neighbouring element at each atom."""
    result = []
    for atom in mol.GetAtoms():
        counts = {}
        for bond in atom.GetBonds():
            excess = int(bond.GetBondTypeAsDouble()) - 1
            if excess:
                element = bond.GetOtherAtom(atom).GetAtomicNum()
                counts[element] = counts.get(element, 0) + excess
        result.append(counts)
    return result


def attached_pair(left, right, size):
    frame = Chem.MolFromSmiles("FCCl")
    offsets = (frame.GetNumAtoms(), frame.GetNumAtoms() + left.GetNumAtoms())
    joined = Chem.RWMol(Chem.CombineMols(Chem.CombineMols(frame, left), right))
    ports = tuple(offset + size for offset in offsets)
    for port in ports:
        joined.AddBond(1, port, Chem.BondType.SINGLE)
    molecule = joined.GetMol()
    Chem.SanitizeMol(molecule)
    return molecule, offsets, ports


def check_case(writer, name, size, methyl_sites, *, elevated=None, nitrogen=None,
               strict_sphere=None):
    arms = tuple(ring(size, phase, methyl_sites, elevated=elevated, nitrogen=nitrogen)
                 for phase in (0, 1))
    left, right = arms
    source_smiles = tuple(Chem.MolToSmiles(arm) for arm in arms)
    assert source_smiles[0] != source_smiles[1]
    formula = rdMolDescriptors.CalcMolFormula(left)
    assert formula == rdMolDescriptors.CalcMolFormula(right)
    if elevated is not None:
        assert tuple(sum(b.GetBondType() == Chem.BondType.TRIPLE for b in arm.GetBonds())
                     for arm in arms) == (1, 0)
    tied = strict_sphere is None
    assert (element_sums(left) == element_sums(right)) == tied
    molecule, offsets, ports = attached_pair(left, right, size)
    expected = "through_centres_1b_tie" if tied else "strict"
    expected_sphere = size + 2 if tied else strict_sphere
    for order in (ports, ports[::-1]):
        result = compare_carriers(molecule, 1, order, origins=True, localized=True)
        assert (result.status, result.sphere) == (expected, expected_sphere)
        assert result.senior == (None if tied else ports[1])

    for marks in ((), (0,), (1,), (0, 1)):
        labelled = Chem.Mol(molecule)
        for arm in marks:
            labelled.GetAtomWithIdx(offsets[arm] + 4).SetIsotope(13)
        hands = tuple(build_carriers(labelled, 1, order, localized=True).clockwise()
                      for order in (ports, ports[::-1]))
        if not tied or marks == (1,):
            assert hands == ("S", "R")
        elif marks == (0,):
            assert hands == ("R", "S")
        else:
            assert hands == (None, None)
        writer.writerow((name, formula, *source_smiles, "+".join("AB"[i] for i in marks)
                         or "none", expected, expected_sphere, *(h or "tie" for h in hands),
                         Chem.MolToSmiles(labelled)))


def main():
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("case", "parent_formula", "parent_A", "parent_B", "ring_C5_13C",
                     "through_1b", "sphere_decided_or_completed", "through_2_AB", "through_2_BA",
                     "attached_molecule"))
    # Independent connection tables with double bonds at locants 1,3,5,7.
    # Number from a methyl carbon's ring neighbour along its double bond.
    for phase, smiles in enumerate(("CC1=CC=C(C)C=CC=C1", "CC1=CC=CC=C(C)C=C1")):
        reference = Chem.MolFromSmiles(smiles)
        assert Chem.MolToSmiles(ring(8, phase, (0, 3))) == Chem.MolToSmiles(reference)
    check_case(writer, "dimethylcyclooctatetraene", 8, (0, 3))
    check_case(writer, "alkyne_vs_cumulatriene", 12, (0,), elevated=2)
    check_case(writer, "aza_alkyne_vs_cumulatriene", 12, (0,), elevated=2, nitrogen=6,
               strict_sphere=8)
    # Each changed carbon still faces nitrogen on both shifted edges and vice versa.
    # The methyl sites cut the cyclic word into three gaps of different lengths.
    check_case(writer, "alternating_CN_ring", 12, (0, 2, 6), nitrogen=range(1, 12, 2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
