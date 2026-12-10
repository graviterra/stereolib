"""Exercise unequal methylene-bridge Rule 1a through the public alkene reader."""
from pathlib import Path
import sys
from unittest.mock import patch

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import polycyclic_alkene_priority as reader


def drawing(long, short, trans):
    """OPSIN's drawing order: hub, long bridge, hub, short bridge."""
    left, right = ("\\", "/") if trans else ("/", "\\")
    return f"C{left}1=2{right}{'C' * long}/C2/{'C' * short}1"


def check(reading, long, short, descriptor):
    assert reading.descriptor == descriptor, reading
    for end in reading.ends:
        assert sorted(end.bridge_lengths) == [short, long]
        assert end.senior == end.ligands[end.bridge_lengths.index(short)]
        assert (end.rule, end.sphere) == ("1a", short + 2)
        assert end.states == 3 * (long + short) + 2
        assert end.unfolded_occurrences is None and end.retained_occurrences == 0
        assert end.physical_exchange_atoms == 0


def main():
    for long, short in ((2, 1), (3, 2), (8, 7), (10, 8), (2001, 2000)):
        for trans, descriptor in ((False, "Z"), (True, "E")):
            result = reader.read_smiles(drawing(long, short, trans))
            check(result, long, short, descriptor)
            if short == 1:
                assert result.ends[0].senior == result.ends[1].senior

    for trans, descriptor in ((True, "E"), (False, "Z")):
        smiles = drawing(5, 4, trans)
        expanded = reader.read_smiles(smiles, 25)
        physical = reader.read_smiles(smiles, 29)
        check(physical, 5, 4, descriptor)
        assert expanded.descriptor == descriptor
        for full, quick in zip(expanded.ends, physical.ends, strict=True):
            assert (full.senior, full.rule, full.sphere) == (quick.senior, "1a", 6)
            assert full.states <= 25 and full.unfolded_occurrences is not None and full.bridge_lengths is None

    text = drawing(10, 8, True)
    mol = Chem.MolFromSmiles(text)
    budget = Chem.AddHs(mol).GetNumAtoms()
    check(reader.read(mol, budget), 10, 8, "E")
    try:
        reader.read(mol, 1)
    except reader.StateLimitError:
        pass
    else:
        raise AssertionError("One state was insufficient to certify this comparison")

    # Independently use the retained comparison on the smaller plain skeletons.
    for long in range(2, 8):
        for short in range(1, long):
            mol = Chem.MolFromSmiles(drawing(long, short, False))
            quick = reader.read(mol)
            with patch.object(reader, "_unequal_bridge_lengths", return_value=None):
                full = reader.read(mol)
            assert [(e.senior, e.rule, e.sphere) for e in quick.ends] == [
                (e.senior, e.rule, e.sphere) for e in full.ends]

    # Change only real isotope masses even on the initially favoured long path.
    mol = Chem.AddHs(Chem.MolFromSmiles(text))
    for index, isotope in ((0, 13), (1, 14), (2, 13), (12, 13)):
        mol.GetAtomWithIdx(index).SetIsotope(isotope)
    hydrogen = next(a for a in mol.GetAtomWithIdx(1).GetNeighbors() if a.GetAtomicNum() == 1)
    hydrogen.SetIsotope(2)
    check(reader.read(mol), 10, 8, "E")
    permuted = Chem.RenumberAtoms(mol, list(reversed(range(mol.GetNumAtoms()))))
    check(reader.read(permuted), 10, 8, "E")

    # Preserve the existing priority and tie paths beyond this narrow family.
    for smiles in ("C1=2CCCC/C2/CCCC1", "C1=2CC(C)CCC2CCCC1", "C1=2CCOCCC2CCCC1",
                   "C1=2CC=CCC2CCCC1", "C1=2C[C@H]([2H])CCC2CCCC1", "CC=C(C)C"):
        mol = Chem.MolFromSmiles(smiles)
        focus = next(b.GetIdx() for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
        if smiles.count("=") == 2:
            focus = mol.GetBondBetweenAtoms(0, next(a.GetIdx() for a in mol.GetAtomWithIdx(0).GetNeighbors()
                                                    if a.GetDegree() == 3)).GetIdx()
        actual = reader.read(mol, bond_index=focus)
        with patch.object(reader, "_unequal_bridge_lengths", return_value=None):
            assert actual == reader.read(mol, bond_index=focus)
        assert all(e.bridge_lengths is None for e in actual.ends)
    print("21 exact generic comparisons; both geometries at 5 sizes through [2001.2000.0]; "
          "isotope, atom order, budget and six fallback controls passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
