"""Check all single bridge-carbon isotope placements in alternating four-arc cages."""

from collections import Counter
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


FIXTURE = Path(__file__).resolve().parents[2] / "docs/papers/data/crosslinked-alkene/balanced.sdf"


def specimen(m, c, left, right, same_side):
    mol = Chem.RWMol()
    for _ in range(6):
        mol.AddAtom(Chem.Atom(6))
    mol.AddBond(0, 1, Chem.BondType.DOUBLE)

    def path(start, end, length):
        interior = [mol.AddAtom(Chem.Atom(6)) for _ in range(length - 1)]
        sites = [start, *interior, end]
        for a, b in zip(sites, sites[1:]):
            mol.AddBond(a, b, Chem.BondType.SINGLE)
        return sites

    tails = [[path(0, 2 + i, left) for i in (0, 1)], [path(1, 4 + j, right) for j in (0, 1)]]
    arcs = {(i, j): path(2 + i, 4 + j, m if i == j else c) for i in (0, 1) for j in (0, 1)}
    mol = mol.GetMol()
    Chem.SanitizeMol(mol)
    axis = mol.GetBondBetweenAtoms(0, 1)
    axis.SetStereoAtoms(tails[0][0][1], tails[1][0][1])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if same_side else Chem.BondStereo.STEREOTRANS)
    return mol, tails, arcs


def expected_pairings(m, c, tails, arcs):
    """True means the two senior attachments have matching port subscripts."""
    shortest = None if m == c else m < c
    by_site = {atom: shortest for pair in tails for tail in pair for atom in tail[1:]}
    for (i, j), sites in arcs.items():
        own, other = (m, c) if i == j else (c, m)
        for t, atom in enumerate(sites[1:-1], 1):
            if own <= other or abs(2 * t - own) < other:
                by_site[atom] = i == j
            else:
                by_site[atom] = shortest
    return by_site


def descriptor(mol):
    for entry in (*mol.GetAtoms(), *mol.GetBonds()):
        if entry.HasProp("_CIPCode"):
            entry.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    axis = mol.GetBondBetweenAtoms(0, 1)
    return axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None


def expect(mol, marks, wanted):
    labelled = Chem.Mol(mol)
    for atom in marks:
        labelled.GetAtomWithIdx(atom).SetIsotope(13)
    found = descriptor(labelled)
    assert found == wanted, (marks, wanted, found)


def sweep():
    graphs = singles = doubles = boundaries = 0
    for m in range(1, 9):
        for c in range(1, 9):
            for left, right in [(2, 5), (3, 4), (4, 3), (3, 3)]:
                graphs += 1
                for same_side in (False, True):
                    mol, tails, arcs = specimen(m, c, left, right, same_side)
                    expect(mol, [], None)
                    sites = expected_pairings(m, c, tails, arcs)
                    assert set(sites) == set(range(2, mol.GetNumAtoms()))
                    for atom, pairing in sites.items():
                        wanted = None if pairing is None else ("Z" if pairing == same_side else "E")
                        expect(mol, [atom], wanted)
                    singles += len(sites)
                    for i in (0, 1):
                        expect(mol, [tails[0][0][1], tails[1][i][1]],
                               "Z" if (i == 0) == same_side else "E")
                        doubles += 1
                    if m != c:
                        u, v = max(m, c), min(m, c)
                        rare = Counter(sites.values())[m > c]
                        assert rare == 2 * (v - int((u - v) % 2 == 0))
                        boundaries += sum(
                            abs(2 * t - u) == v for t in range(1, u)
                        ) * 2  # two longer arcs
    print(f"{graphs} ordered parameter sets; {singles} single-label and {doubles} two-label frames")
    print(f"{boundaries} single-label frames on equal-distance boundaries of unequal arcs")


def check_held_out_11_3():
    """Independent frozen prediction: strict window 11 < 2t+3 < 17.

    Thus t=4 and t=7 are boundary ties resolved toward the shorter arc;
    only t=5,6 select both attachments of the chosen long arc.
    """
    for same_side, expected in [(True, ("E", "Z", "Z", "E")),
                                (False, ("Z", "E", "E", "Z"))]:
        mol, _, arcs = specimen(11, 3, 3, 4, same_side)
        for t, wanted in zip((4, 5, 6, 7), expected):
            expect(mol, [arcs[(0, 0)][t]], wanted)
    print("Held-out 11/3 long arc t=4,5,6,7: cis E Z Z E; trans Z E E Z")


def carbon_bonds(mol):
    return {
        (min(bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()),
         max(bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()), bond.GetBondType())
        for bond in mol.GetBonds()
        if bond.GetBeginAtom().GetAtomicNum() == bond.GetEndAtom().GetAtomicNum() == 6
    }


def check_balanced_coordinates():
    parent = Chem.SDMolSupplier(str(FIXTURE), removeHs=False)[0]
    assert parent.GetNumAtoms() == 64
    template, _, arcs = specimen(3, 3, 3, 4, False)
    assert carbon_bonds(template) == carbon_bonds(parent)
    positions = parent.GetConformer().GetPositions()
    constitution = []
    stereo = []
    for edge, expected, junction_codes in [((0, 0), "E", "SSSS"), ((0, 1), "Z", "RRSS")]:
        mol = Chem.Mol(parent)
        mol.GetAtomWithIdx(arcs[edge][1]).SetIsotope(13)
        Chem.RemoveStereochemistry(mol)
        constitution.append(Chem.MolToSmiles(Chem.RemoveHs(mol), isomericSmiles=True))
        Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
        assert descriptor(mol) == expected
        assert "".join(mol.GetAtomWithIdx(i).GetProp("_CIPCode") for i in range(2, 6)) == junction_codes
        assert (mol.GetConformer().GetPositions() == positions).all()
        stereo.append(Chem.MolToSmiles(Chem.RemoveHs(mol), isomericSmiles=True))
        # Reflection preserves all distances and same/opposite alkene sides,
        # hence E/Z, while reversing every tetrahedral handedness. This
        # independently distinguishes a mirror from a changed isotope site.
        mirror = Chem.Mol(mol)
        conformer = mirror.GetConformer()
        for atom in range(mirror.GetNumAtoms()):
            point = conformer.GetAtomPosition(atom)
            conformer.SetAtomPosition(atom, (-point.x, point.y, point.z))
        Chem.RemoveStereochemistry(mirror)
        Chem.AssignStereochemistryFrom3D(mirror, replaceExistingTags=True)
        assert descriptor(mirror) == expected
        inverted = junction_codes.translate(str.maketrans("RS", "SR"))
        assert "".join(mirror.GetAtomWithIdx(i).GetProp("_CIPCode") for i in range(2, 6)) == inverted
        assert Chem.MolToSmiles(Chem.RemoveHs(mirror), isomericSmiles=True) != stereo[-1]
    assert constitution[0] == constitution[1] and "13" in constitution[0]
    assert stereo[0] != stereo[1]
    print("Balanced 3/3 cage, identical isotope-labelled constitution and coordinates, E versus Z")


if __name__ == "__main__":
    print("RDKit", rdBase.rdkitVersion)
    check_balanced_coordinates()
    check_held_out_11_3()
    sweep()
