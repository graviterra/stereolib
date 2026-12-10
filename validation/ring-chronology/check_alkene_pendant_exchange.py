"""Replay explicit pendant exchange certificates and a retained Rule 3 decline."""

import sys
from collections import Counter
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_pendant_exchange import interchangeable_pendants
from polycyclic_alkene_priority import read_tetrahedral

ST = Chem.BondStereo


def molecule(smiles):
    return Chem.AddHs(Chem.MolFromSmiles(smiles))


def substituents(m, end, partner):
    return tuple(
        a.GetIdx()
        for a in m.GetAtomWithIdx(end).GetNeighbors()
        if a.GetIdx() != partner
    )


def test_controls():
    for arm, answer in (
        ("CC", True),
        ("CO", True),
        ("[C@H](F)Cl", False),
        ("C(F)Cl", False),
        ("C1CC1", False),
        ("C=CCl", False),
    ):
        m = molecule(f"FC(Cl)=C({arm}){arm}")
        arms = substituents(m, 3, 1)
        assert interchangeable_pendants(m, 3, arms, (1,)) == answer
        assert not interchangeable_pendants(m, 3, arms, (arms[0],))
    m = molecule("FC(Cl)=C1CCCC1")
    assert not interchangeable_pendants(m, 3, substituents(m, 3, 1), (1,))
    m = molecule("FC(Cl)=C(CC)C[13CH3]")
    assert not interchangeable_pendants(m, 3, substituents(m, 3, 1), ())
    # Each pendant starts at an alkene carbon. The carrier on this end may
    # be the parent across the attachment itself or its opposite H.
    m = molecule("FC(Cl)=C(C=CCl)C=CCl")
    arms = substituents(m, 3, 1)
    for arm in arms:
        b = next(
            b
            for b in m.GetAtomWithIdx(arm).GetBonds()
            if b.GetBondType() == Chem.BondType.DOUBLE
        )
        far = b.GetOtherAtomIdx(arm)
        cl = next(
            a.GetIdx()
            for a in m.GetAtomWithIdx(far).GetNeighbors()
            if a.GetAtomicNum() == 17
        )
        b.SetStereoAtoms(3, cl)
        b.SetStereo(ST.STEREOCIS)
    assert interchangeable_pendants(m, 3, arms, ())
    b.SetStereo(ST.STEREOTRANS)
    assert not interchangeable_pendants(m, 3, arms, ())
    hydrogen = next(
        a.GetIdx()
        for a in m.GetAtomWithIdx(arm).GetNeighbors()
        if a.GetAtomicNum() == 1
    )
    b.SetStereoAtoms(hydrogen, cl)
    assert interchangeable_pendants(m, 3, arms, ())
    reversed_axis = Chem.RWMol(m)
    reversed_axis.RemoveBond(arm, far)
    reversed_axis.AddBond(far, arm, Chem.BondType.DOUBLE)
    reverse = reversed_axis.GetBondBetweenAtoms(far, arm)
    reverse.SetStereoAtoms(cl, hydrogen)
    reverse.SetStereo(ST.STEREOTRANS)
    Chem.SanitizeMol(reversed_axis)
    assert interchangeable_pendants(reversed_axis, 3, arms[::-1], (1,))
    # Either end of the external C=C can carry the certifiable twin ligands.
    both = molecule("C(CC)(CC)=C(CC)CC")
    axis = next(b for b in both.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
    u, v = axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()
    for near, far_end in ((u, v), (v, u)):
        rays = substituents(both, near, far_end)
        assert interchangeable_pendants(both, near, rays, (far_end,))
        distal = next(
            a.GetIdx()
            for a in both.GetAtomWithIdx(rays[0]).GetNeighbors()
            if a.GetIdx() != near
        )
        assert not interchangeable_pendants(both, near, rays, (distal,))
    b.SetStereo(ST.STEREOANY)
    assert not interchangeable_pendants(m, 3, arms, ())


def test_seed_case():
    # Seed 98913, draw 30. Carriers are the original explicit-H physical IDs.
    arm = "C1CC(=C(C=C(C)CC)C=C(C)CC)CC1"
    m = Chem.MolFromSmiles(f"F[C@](Cl)({arm}){arm}", sanitize=False)
    Chem.SanitizeMol(m)
    m = Chem.AddHs(m)
    for u, v, a, b, cis in (
        (5, 6, 4, 7, True),
        (7, 8, 6, 10, False),
        (12, 13, 6, 15, True),
        (21, 22, 20, 28, False),
        (23, 24, 22, 25, False),
        (28, 29, 72, 31, False),
    ):
        bond = m.GetBondBetweenAtoms(u, v)
        bond.SetStereoAtoms(a, b)
        bond.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    order = list(range(m.GetNumAtoms()))
    shuffle = order.copy()
    Random(98913).shuffle(shuffle)
    for ids in (order, shuffle):
        g = Chem.RenumberAtoms(m, ids)
        projected = []
        for end, partner in ((6, 5), (22, 21)):
            i, j = ids.index(end), ids.index(partner)
            projected.append(
                interchangeable_pendants(g, i, substituents(g, i, j), (ids.index(1),))
            )
        assert projected == [False, True], projected
        for atom in g.GetAtoms():
            if atom.HasProp("_CIPCode"):
                atom.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(g)
        focus = ids.index(1)
        assert g.GetAtomWithIdx(focus).GetProp("_CIPCode") == "R"
        g.GetAtomWithIdx(focus).ClearProp("_CIPCode")
        assert read_tetrahedral(g, focus).descriptor == "R"


def test_seeded_panel():
    # Keep the order of templates and carrier draws fixed for seed 98913.
    arms = (
        "CC=CC",
        "CC=C(C)CC",
        "C1CCC(=CC)CC1",
        "C1CC(=CC)C(=CC)C1",
        "CC(=CC)CC",
        "C1CC(=C(F)Cl)CC1",
        "C1CC2C(=CC)C1CC2",
        "C1CCC(=C(C)CC)CC1",
        "C1CC2(CC1)CC(=CC)C2",
        "C1C(=CC)CC1",
        "C1CC(=CC)CC(=CC)C1",
        "C1CC(=C(C=C(C)CC)C=C(C)CC)CC1",
        "C1C(=CC)CC(=CC)C1",
        "CC(C=C(C)CC)C=C(C)CC",
        "C1CC(=C(F)Cl)C(C(=CC)CC)C1",
    )
    rng = Random(98913)
    counts = Counter()
    for draw in range(420):
        arm = rng.choice(arms)
        # Preserve the root hand until the identical arms receive their pairings.
        mol = Chem.MolFromSmiles(f"F[C@](Cl)({arm}){arm}", sanitize=False)
        Chem.SanitizeMol(mol)
        mol = Chem.AddHs(mol)
        for bond in mol.GetBonds():
            if bond.GetBondType() == Chem.BondType.DOUBLE:
                u, v = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
                left = rng.choice(substituents(mol, u, v))
                right = rng.choice(substituents(mol, v, u))
                bond.SetStereoAtoms(left, right)
                bond.SetStereo(rng.choice((ST.STEREOCIS, ST.STEREOTRANS)))
        oracle = Chem.Mol(mol)
        for site in (*oracle.GetAtoms(), *oracle.GetBonds()):
            site.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(oracle)
        root = oracle.GetAtomWithIdx(1)
        expected = root.GetProp("_CIPCode") if root.HasProp("_CIPCode") else None
        actual = read_tetrahedral(mol, 1).descriptor
        assert actual == expected, (draw, arm, actual, expected)
        counts[actual] += 1
    assert counts == {"R": 89, "S": 104, None: 227}, counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    test_controls()
    test_seed_case()
    test_seeded_panel()
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "passed certificate controls, two numberings of draw 30, and all 420 seeded cases (89 R, 104 S, 227 unassigned)",
    )
