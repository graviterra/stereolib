"""Exercise the signed-orbit audit on carbon alkene and tetrahedral records."""

from pathlib import Path
from itertools import product
import sys

from rdkit import Chem, rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_pairing_action import _Graph
from cip_site_orbits import audit, winner_constraints
from polycyclic_alkene_priority import read


DIMER = "C1=C(/CCCCCCC/C2=C/CCCCCC2)CCCCCC/1"
DIENE = r"C/C=C(/CC)CCCC/C1=C/C=C(/CCCC/C(=C\C)CC)CCCC1"


def check_record(text, labels, changes):
    mol = Chem.MolFromSmiles(text)
    before = Chem.MolToSmiles(mol)
    answer = audit(mol)
    assert Chem.MolToSmiles(mol) == before
    assert answer["complete"] and not answer["unresolved_pairs"]
    assert answer["minimum_changes_lower_bound"] == changes
    assert sorted(sorted(row["labels"]) for row in answer["orbits_found"]) == sorted(labels)
    graph = _Graph(mol, None, keep_all_frames=True)
    for w in answer["witnesses"]:
        pins = dict(zip(w["from"], w["to"], strict=True))
        assert graph.verifies(pins, w["atom_image"])
    return mol


def check_winner_constraints():
    def focus(mol):
        return next(b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)

    base = Chem.MolFromSmiles("CCCCCCCC1=C(CCCCCCC)CCCCCC1")
    original = focus(base)
    p, q = original.GetBeginAtomIdx(), original.GetEndAtomIdx()
    ring_left, = [b.GetOtherAtomIdx(p) for b in base.GetAtomWithIdx(p).GetBonds()
                  if b.IsInRing() and b.GetIdx() != original.GetIdx()]
    ring_right, = [b.GetOtherAtomIdx(q) for b in base.GetAtomWithIdx(q).GetBonds()
                   if b.IsInRing() and b.GetIdx() != original.GetIdx()]
    pendant, = [b.GetOtherAtomIdx(q) for b in base.GetAtomWithIdx(q).GetBonds() if not b.IsInRing()]
    for reverse, reorder, change_ref, trans in product((False, True), repeat=4):
        m = Chem.RWMol(base)
        if reorder:
            m.RemoveBond(q, pendant)
            m.AddBond(q, pendant, Chem.BondType.SINGLE)
        if reverse:
            m.RemoveBond(p, q)
            m.AddBond(q, p, Chem.BondType.DOUBLE)
        Chem.SanitizeMol(m)
        bond = focus(m)
        refs = (ring_left, pendant if change_ref else ring_right)
        bond.SetStereoAtoms(*(refs[::-1] if reverse else refs))
        bond.SetStereo(Chem.BondStereo.STEREOTRANS if trans ^ change_ref else Chem.BondStereo.STEREOCIS)
        index = bond.GetIdx()
        result = audit(m, winner_bond=index)
        assert result["complete"] and result["conditional_on_strict_transport_respecting_priorities"]
        assert result["possible_descriptors"] == ["E" if trans else "Z"]
        assert len(result["winner_candidates"]) == 2
        assert {tuple(row["atoms"]) if not reverse else tuple(row["atoms"][::-1])
                for row in result["winner_candidates"]} == {
                    (ring_left, ring_right),
                    (next(b.GetOtherAtomIdx(p) for b in m.GetAtomWithIdx(p).GetBonds()
                          if not b.IsInRing()), pendant),
                }
        graph = _Graph(m, None, keep_all_frames=True)
        for row in result["stabilizer_actions"]:
            assert row["flip_left"] == row["flip_right"]
            if row["status"] == "witness":
                image = row["atom_image"]
                assert graph.verifies({}, image)
                for side, end in enumerate(result["axis"]):
                    dest = side ^ row["swap_ends"]
                    assert image[end] == result["axis"][dest]
                    for j, port in enumerate(result["ports"][side]):
                        assert image[port] == result["ports"][dest][j ^ row["flip_left"]]
        limited = winner_constraints(m, index, max_states=0)
        assert not limited["complete"] and limited["possible_descriptors"] == ["E", "Z"]
        assert len(limited["winner_candidates"]) == 4

    for text, pair_count, letters in (
        ("F/C=C/Cl", 4, ["E", "Z"]),
        ("C[C@H](F)/C=C/[C@H](F)C", 4, ["E", "Z"]),
        ("C[C@H](F)/C=C/[C@@H](F)C", 2, ["E"]),
    ):
        m = Chem.MolFromSmiles(text)
        result = winner_constraints(m, focus(m).GetIdx())
        assert result["complete"] and len(result["winner_candidates"]) == pair_count
        assert result["possible_descriptors"] == letters
    # A formal pairing can be specified on this graph, but the simultaneous
    # interchange of both equivalent ligand pairs fixes no strict winner pair.
    m = Chem.MolFromSmiles("FC(F)=C(Cl)Cl")
    bond = focus(m)
    bond.SetStereoAtoms(0, 4)
    bond.SetStereo(Chem.BondStereo.STEREOCIS)
    result = winner_constraints(m, bond.GetIdx())
    assert result["complete"] and result["winner_candidates"] == result["possible_descriptors"] == []
    # Validate even when a caller supplies an already parsed object.
    missing = Chem.MolFromSmiles("FC=CCl")
    bad_refs = Chem.Mol(missing)
    focus(bad_refs).SetStereo(Chem.BondStereo.STEREOZ)
    m = Chem.MolFromSmiles("F/C=C/Cl")
    Chem.CreateMolSubstanceGroup(m, "SUP").AddAtomWithIdx(0)
    for invalid, idx in ((missing, focus(missing).GetIdx()), (bad_refs, focus(bad_refs).GetIdx()),
                         (base, base.GetNumBonds()), (base, True), (m, focus(m).GetIdx()),
                         (Chem.MolFromSmarts("[#6]=[#6]"), 0)):
        try:
            winner_constraints(invalid, idx)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid winner query was accepted")
    print("C22H42 strict winners force Z for ring-cis and E for ring-trans in both storage directions.")
    print("Remote stereocentres, equivalent ligand pairs, reference order and incomplete search checked.")


def run():
    check_winner_constraints()
    for text, words in ((DIMER, [["E", "Z"]]), (DIENE, [["E", "Z"], ["Z", "Z"]])):
        mol = check_record(text, words, 1)
        for bond in mol.GetBonds():
            if bond.IsInRing() and bond.GetBondType() == Chem.BondType.DOUBLE:
                reading = read(mol, bond_index=bond.GetIdx())
                assert reading.descriptor == "Z"
                assert sorted((end.rule, end.sphere) for end in reading.ends) == [("1a", 1), ("1a", 8)]
    unresolved = audit(Chem.MolFromSmiles(DIMER), max_states=0)
    assert not unresolved["complete"] and unresolved["unresolved_pairs"]
    assert unresolved["minimum_changes_lower_bound"] == 0
    check_record("C[C@H](O)[C@@H](O)C", [["S", "S"]], 0)
    check_record("C[C@H](O)[C@H](O)C", [["R"], ["S"]], 0)
    check_record("[13CH3][C@H](O)[C@@H](O)C", [["S"], ["S"]], 0)
    check_record(DIENE.replace("=C\\C)CC", "=C/C)CC"), [["E"], ["E"], ["Z"], ["Z"]], 0)
    check_record("CCC", [], 0)
    grouped = Chem.MolFromSmiles(DIMER + " |Sg:n:0,1,2:polymer:ht|")
    try:
        audit(grouped)
    except ValueError as error:
        assert "Substance groups" in str(error)
    else:
        raise AssertionError("polymer repeat-unit constraint lost during audit")
    print(f"RDKit {rdBase.rdkitVersion}: one necessary label change in each canonical hydrocarbon.")
    print("Fresh Rule 1a readings on both ring axes of each molecule: Z,Z. Decisive spheres I and VIII.")
    print("Tetrahedral handedness, isotope, no-site, and exhausted-budget controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    run()
