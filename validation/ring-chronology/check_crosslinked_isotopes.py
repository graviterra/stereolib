"""Replay the single-isotope midpoint prediction and the conserved-coordinate example."""

from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


CONFORMER = (
    Path(__file__).resolve().parents[2]
    / "docs/papers/data/crosslinked-alkene/a4-conformer.sdf"
)


def specimen(n, i, j, same_side, reverse_axis=False):
    """Number the alkene 0=1 and both rails from atom 0. Sites i,j are one-based."""
    mol = Chem.RWMol()
    for _ in range(2 * n + 2):
        mol.AddAtom(Chem.Atom(6))
    begin, end = (1, 0) if reverse_axis else (0, 1)
    mol.AddBond(begin, end, Chem.BondType.DOUBLE)
    a = list(range(2, n + 2))
    b = list(range(n + 2, 2 * n + 2))
    for rail in (a, b):
        for source, target in zip([0] + rail, rail + [1]):
            mol.AddBond(source, target, Chem.BondType.SINGLE)
    mol.AddBond(a[i - 1], b[j - 1], Chem.BondType.SINGLE)
    mol.AddBond(b[i - 1], a[j - 1], Chem.BondType.SINGLE)
    mol = mol.GetMol()
    Chem.SanitizeMol(mol)
    axis = mol.GetBondBetweenAtoms(0, 1)
    near, far = (a[-1], a[0]) if reverse_axis else (a[0], a[-1])
    axis.SetStereoAtoms(near, far)
    axis.SetStereo(Chem.BondStereo.STEREOCIS if same_side else Chem.BondStereo.STEREOTRANS)
    return mol, (a, b)


def descriptor(mol, ends=(0, 1)):
    rdCIPLabeler.AssignCIPLabels(mol)
    axis = mol.GetBondBetweenAtoms(*ends)
    return axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None


def check_disjoint_control():
    # Replace the crossed edges by one internal cycle and a methyl branch
    # on each rail. The two components still exchange with both ports fixed.
    for same_side in (True, False):
        base, (a, b) = specimen(10, 2, 6, same_side)
        control = Chem.RWMol(base)
        control.RemoveBond(a[1], b[5])
        control.RemoveBond(b[1], a[5])
        sites = []
        for rail in (a, b):
            control.AddBond(rail[1], rail[5], Chem.BondType.SINGLE)
            methyl = control.AddAtom(Chem.Atom(6))
            control.AddBond(rail[3], methyl, Chem.BondType.SINGLE)
            sites.extend([*rail, methyl])
        base = control.GetMol()
        Chem.SanitizeMol(base)
        assert descriptor(Chem.Mol(base)) is None
        for site in sites:
            mol = Chem.Mol(base)
            mol.GetAtomWithIdx(site).SetIsotope(13)
            assert descriptor(mol) == ("Z" if same_side else "E")
    print("Disjoint branched and cyclic control: all 22 sites in both frames")


def check_series():
    graphs = assignments = reversals = 0
    for n in range(8, 17):
        for i in range(1, n):
            for j in range(i + 2, n + 1, 2):
                if n + 3 - (j - i) < 8:  # shortest cycle containing the target double bond
                    continue
                graphs += 1
                for same_side in (True, False):
                    base, rails = specimen(n, i, j, same_side)
                    reverse_base = None
                    if (n, i, j) == (10, 2, 6):
                        reverse_base, _ = specimen(n, i, j, same_side, reverse_axis=True)
                    assert descriptor(Chem.Mol(base)) is None
                    for rail in rails:
                        for site, atom in enumerate(rail, 1):
                            mol = Chem.Mol(base)
                            mol.GetAtomWithIdx(atom).SetIsotope(13)
                            same_rail = 2 * site == i + j
                            expected = "Z" if same_rail == same_side else "E"
                            assert descriptor(mol) == expected, (n, i, j, site, same_side)
                            assignments += 1
                            if reverse_base is not None:
                                reverse_mol = Chem.Mol(reverse_base)
                                reverse_mol.GetAtomWithIdx(atom).SetIsotope(13)
                                order = list(reversed(range(reverse_mol.GetNumAtoms())))
                                other = Chem.RenumberAtoms(reverse_mol, order)
                                assert descriptor(other, (order.index(1), order.index(0))) == expected
                                reversals += 1
    print(f"{graphs} graphs, {assignments} labelled frames, {reversals} reversed numberings")


def check_coordinates():
    reference = Chem.SDMolSupplier(str(CONFORMER), removeHs=False)[0]
    assert reference.GetNumAtoms() == 58 and reference.GetAtomWithIdx(5).GetIsotope() == 13
    coords = reference.GetConformer().GetPositions()
    light = Chem.Mol(reference)
    light.GetAtomWithIdx(5).SetIsotope(0)
    Chem.RemoveStereochemistry(light)
    Chem.AssignStereochemistryFrom3D(light, replaceExistingTags=True)
    assert descriptor(light) == "E"
    outcomes = {}
    for site, expected in ((3, "Z"), (4, "E"), (5, "Z")):
        mol = Chem.Mol(reference)
        mol.GetAtomWithIdx(5).SetIsotope(0)
        mol.GetAtomWithIdx(1 + site).SetIsotope(13)
        Chem.RemoveStereochemistry(mol)
        Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
        assert (mol.GetConformer().GetPositions() == coords).all()
        outcomes[site] = descriptor(mol)
        assert outcomes[site] == expected, outcomes
    print("Same 58 coordinates, stereo reperceived from 3D:", outcomes)


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    check_coordinates()
    check_disjoint_control()
    check_series()
