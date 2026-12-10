"""Check direct tracer substitution and inversion, including shared carrier atoms."""

import argparse
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

from alkene_isotope_reference import Substitution, isotope_reference
from check_alkene_auxiliaries import pairing
from check_alkene_axis_actions import family, framed


BS = Chem.BondStereo


def focus(mol):
    return next(b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)


def records(mol):
    atoms = tuple((a.GetAtomicNum(), a.GetIsotope(), a.GetChiralTag(), a.GetFormalCharge(),
                   tuple(n.GetIdx() for n in a.GetNeighbors())) for a in mol.GetAtoms())
    bonds = tuple((b.GetBeginAtomIdx(), b.GetEndAtomIdx(), b.GetBondType(), b.GetBondDir(),
                   b.GetStereo(), tuple(b.GetStereoAtoms())) for b in mol.GetBonds())
    coordinates = tuple(tuple(tuple(p) for p in c.GetPositions()) for c in mol.GetConformers())
    return atoms, bonds, coordinates


def verify(mol):
    before = records(mol)
    bond = focus(mol)
    reference = isotope_reference(mol, bond.GetIdx())
    assert records(mol) == before == records(reference.restore())
    marked = {step.atom for step in reference.substitutions}
    assert len(marked) == len(reference.substitutions) in (1, 2)
    assert marked == {i for i in range(mol.GetNumAtoms())
                      if mol.GetAtomWithIdx(i).GetIsotope() != reference.derivative.GetAtomWithIdx(i).GetIsotope()}
    assert all(len(marked.intersection(end.ligands)) == 1 for end in reference.reading.ends)
    ref0, ref1 = bond.GetStereoAtoms()
    same = bond.GetStereo() in (BS.STEREOCIS, BS.STEREOZ)
    l_end, r_end = reference.reading.ends
    for left in l_end.ligands:
        for right in r_end.ligands:
            assert reference.same_side(left, right) == (same ^ (left != ref0) ^ (right != ref1))
    independent = Chem.Mol(reference.derivative)
    rdCIPLabeler.AssignCIPLabels(independent, bondsToLabel=[bond.GetIdx()])
    assert focus(independent).GetProp("_CIPCode") == reference.reading.descriptor
    return reference


def literal(smiles, geometry=BS.STEREOCIS):
    mol = Chem.AddHs(Chem.MolFromSmiles(smiles))
    bond = focus(mol)
    ends = (bond.GetBeginAtom(), bond.GetEndAtom())
    refs = [next(a.GetIdx() for a in p.GetNeighbors() if a.GetIdx() != q.GetIdx())
            for p, q in zip(ends, reversed(ends))]
    bond.SetStereoAtoms(*refs)
    bond.SetStereo(geometry)
    return mol


def controls():
    plain = Chem.MolFromSmiles("C=C")
    unresolved = isotope_reference(plain, 0)
    assert unresolved.reading.descriptor is None and unresolved.restore().GetNumAtoms() == 6
    for geometry, expected in ((BS.STEREOCIS, "Z"), (BS.STEREOTRANS, "E")):
        ethene = verify(literal("C=C", geometry))
        assert [s.new_isotope for s in ethene.substitutions] == [2, 2]
        assert ethene.reading.descriptor == expected
        rdCIPLabeler.AssignCIPLabels(ethene.derivative)
        assert focus(ethene.derivative).GetProp("_CIPCode") == expected
        ethene.derivative.GetAtomWithIdx(0).SetIntProp("_CIPRank", 1)
        restored = ethene.restore()
        for site in (*restored.GetAtoms(), *restored.GetBonds()):
            assert not site.HasProp("_CIPCode") and not site.HasProp("_CIPRank")
        rdCIPLabeler.AssignCIPLabels(restored)
        assert not focus(restored).HasProp("_CIPCode")
    shared = verify(literal("[13CH2]1C=C1"))
    assert shared.substitutions == (Substitution(0, 13, 14),)
    alternate = verify(literal("[14CH2]1C=C1"))
    assert len(alternate.substitutions) == 2 and all(s.new_isotope == 2 for s in alternate.substitutions)
    # Constitution wins over the heavier tracer on F in comparison with Cl.
    halogens = verify(literal("FC(Cl)=C(Br)I"))
    assert all(s.atom != e.senior for s, e in zip(halogens.substitutions, halogens.reading.ends))
    heavier_partner = literal("C=C")
    heavier_partner.GetAtomWithIdx(3).SetIsotope(2)
    assert verify(heavier_partner).substitutions[0] == Substitution(2, 0, 3)
    exhausted = literal("C=C")
    exhausted.GetAtomWithIdx(2).SetIsotope(3)
    try:
        isotope_reference(exhausted, focus(exhausted).GetIdx())
    except ValueError as exc:
        assert "No available heavier tracer" in str(exc)
    else:
        raise AssertionError("accepted an unavailable hydrogen tracer")


def cages(coordinates):
    for name, same in (("cis", True), ("trans", False)):
        if coordinates is None:
            mol = Chem.AddHs(framed(family(8, "ether", label=0), not same).mol)
        else:
            mol = Chem.MolFromMolFile(str(coordinates / f"hub-13C-{name}.mol"), removeHs=False)
            assert mol is not None
            # The archived MOLs store coordinates and omit the literal focus record.
            measured = pairing(mol.GetConformer().GetPositions(), 0, 1, 2, 4, 3, 5)
            assert measured == same
            focus(mol).SetStereoAtoms(2, 3)
            focus(mol).SetStereo(BS.STEREOCIS if measured else BS.STEREOTRANS)
        reference = verify(mol)
        assert len(reference.substitutions) == 2
        assert reference.same_side(2, 3) == same


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--coordinates", type=Path, help="Directory containing the two archived hub-13C MOLs")
    controls()
    cages(parser.parse_args().coordinates)
    print("Direct isotope covers, derivative priorities and literal carrier inversion verified.")
