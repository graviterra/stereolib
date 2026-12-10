"""Replay a rank-two hydrocarbon reversal under dimethyl saturation.

Index 0 is the focus and 1 is its alkene partner. Compare the original
ring arm toward 2 with the pendant arm toward 5. Each starts with k extra
methylenes. The control moves methyl 8 from atom 6 to atom 5.
"""

from check_alkene_tetrahedral_transfer import difference, rows, saturated
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def counterexample(k=0, control=False):
    graph = Chem.RWMol()
    for _ in range(18):
        graph.AddAtom(Chem.Atom(6))
    graph.AddBond(0, 1, Chem.BondType.DOUBLE)
    for a, b in [
        (1, 3),
        (3, 2),  # ring continuation ends at 2
        (5, 6),
        (6, 7),
        (7, 5),  # cyclopropyl ring
        (5 if control else 6, 8),
        (6, 9),
        (7, 10),
        (3, 11),
        (3, 12),
        (2, 4),
        (4, 13),
        (4, 14),
        (14, 15),
        (14, 16),
        (14, 17),
    ]:
        graph.AddBond(a, b, Chem.BondType.SINGLE)
    arms = []
    for tip in (2, 5):
        prev = 0
        for _ in range(k):
            nxt = graph.AddAtom(Chem.Atom(6))
            graph.AddBond(prev, nxt, Chem.BondType.SINGLE)
            if prev == 0:
                arms.append(nxt)
            prev = nxt
        graph.AddBond(prev, tip, Chem.BondType.SINGLE)
        if k == 0:
            arms.append(tip)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    return mol, arms


def compare(mol, arms):
    explicit = Chem.AddHs(mol)
    return difference(*(rows(explicit, 0, a) for a in arms))


def ring_geometries(alkene, ring_arm):
    geometries = []
    stereo_tags = set()
    labels = []
    for stereo in [Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS]:
        mol = Chem.Mol(alkene)
        bond = mol.GetBondBetweenAtoms(0, 1)
        bond.SetStereoAtoms(ring_arm, 3)
        bond.SetStereo(stereo)
        Chem.SetDoubleBondNeighborDirections(mol)
        smi = Chem.MolToSmiles(mol)
        parsed = Chem.MolFromSmiles(smi)
        (double,) = [
            b for b in parsed.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE
        ]
        assert double.GetStereo() in (Chem.BondStereo.STEREOE, Chem.BondStereo.STEREOZ)
        stereo_tags.add(double.GetStereo())
        assert Chem.MolToSmiles(parsed) == smi
        rdCIPLabeler.AssignCIPLabels(parsed)
        labels.append(double.GetProp("_CIPCode"))
        geometries.append(smi)
    assert labels == ["E", "Z"], labels
    assert len(stereo_tags) == 2
    assert geometries[0] != geometries[1]
    return geometries


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for k in (*range(13), 20):
        for control in (False, True):
            alkene, arms = counterexample(k, control)
            assert len(Chem.GetMolFrags(alkene)) == 1
            assert alkene.GetNumBonds() - alkene.GetNumAtoms() + 1 == 2
            assert alkene.GetNumAtoms() == 18 + 2 * k
            result = tuple(compare(m, arms) for m in (alkene, saturated(alkene)))
            expected = (
                ((-1, k + 2), (-1, k + 2)) if control else ((-1, k + 5), (1, k + 5))
            )
            assert result == expected, (k, control, result)
            if k == 4 and not control:
                print(
                    "8-membered ring, cis and trans input:",
                    *ring_geometries(alkene, arms[0]),
                )
    print("14 radii, each with reversal and unchanged control, checked.")


if __name__ == "__main__":
    main()
