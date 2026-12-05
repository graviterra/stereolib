"""Generate two rounded conformers per decorated cyclobutanone oxime and label both mirrors."""
import json

from rdkit import Chem, rdBase
from rdkit.Chem import AllChem, rdCIPLabeler


# The imine is 0=4, the opposite methine is 2, and atoms 6 through 11 form the pendant.
BASE = [(i, (i + 1) % 4) for i in range(4)]
BASE += [(2, 6), (4, 5)] + [(6 + i, 6 + (i + 1) % 6) for i in range(6)]
DECORATIONS = {
    "ethyl": [(8, 12), (12, 13)],
    "isopropyl": [(8, 12), (12, 13), (12, 14)],
    "ethyl-and-methyl": [(8, 12), (12, 13), (10, 14)],
    "fused": [(7, 10)],
    "bridged": [(7, 12), (12, 10)],
    "methyl-fused": [(7, 10), (8, 12)],
    "methyl-bridged": [(7, 12), (12, 10), (8, 13)],
    "spiro": [(8, 12), (12, 13), (13, 8)],
    "cyclopropyl": [(8, 12), (12, 13), (13, 14), (14, 12)],
    "symmetric-dimethyl": [(8, 12), (10, 13)],
}


def descriptors(molecule, points, reflect):
    """Supply local stereo from the rounded coordinates, then let RDKit rank the ligands."""
    mol = Chem.Mol(molecule)
    conf = mol.GetConformer()
    for i, (x, y, z) in enumerate(points):
        conf.SetAtomPosition(i, ((-x if reflect else x) / 10000, y / 10000, z / 10000))
    Chem.AssignAtomChiralTagsFromStructure(mol, replaceExistingTags=True)
    for atom in mol.GetAtoms():
        if (atom.GetAtomicNum() != 6 or atom.GetDegree() != 4
                or sum(n.GetAtomicNum() == 1 for n in atom.GetNeighbors()) > 1):
            atom.SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    axis = conf.GetAtomPosition(4) - conf.GetAtomPosition(0)
    oxygen = conf.GetAtomPosition(5) - conf.GetAtomPosition(4)
    oxygen_side = axis.CrossProduct(oxygen)
    sides = [axis.CrossProduct(conf.GetAtomPosition(i) - conf.GetAtomPosition(0)).DotProduct(oxygen_side)
             for i in (1, 3)]
    if sides[0] * sides[1] >= 0:
        raise ValueError("ambiguous imine geometry")
    bond = mol.GetBondBetweenAtoms(0, 4)
    bond.SetStereoAtoms(1, 5)
    bond.SetStereo(Chem.BondStereo.STEREOCIS if sides[0] > 0 else Chem.BondStereo.STEREOTRANS)
    for item in [*mol.GetAtoms(), *mol.GetBonds()]:
        if item.HasProp("_CIPCode"):
            item.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return [item.GetProp("_CIPCode") for item in (bond, mol.GetAtomWithIdx(2))]


def sample(name, extra, seed, invert_distal=False):
    graph = Chem.RWMol()
    for j in range(max(max(edge) for edge in BASE + extra) + 1):
        graph.AddAtom(Chem.Atom({4: "N", 5: "O"}.get(j, "C")))
    graph.AddBond(0, 4, Chem.BondType.DOUBLE)
    for a, b in BASE + extra:
        graph.AddBond(a, b, Chem.BondType.SINGLE)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    mol = Chem.AddHs(mol)
    if AllChem.EmbedMolecule(mol, randomSeed=seed) != 0 or AllChem.UFFOptimizeMolecule(mol, maxIters=1000) != 0:
        raise ValueError(f"conformer failed for {name} at seed {seed}")
    conf = mol.GetConformer()
    points = [[round(x * 10000) for x in conf.GetAtomPosition(i)] for i in range(mol.GetNumAtoms())]
    if invert_distal:
        # Exchange the methyl and H rays at C8. Translate the three methyl H
        # atoms with their carbon. Every other centre retains its ligand coordinates.
        methyl = 12
        h, = [a.GetIdx() for a in mol.GetAtomWithIdx(8).GetNeighbors() if a.GetAtomicNum() == 1]
        shift = [v - u for u, v in zip(points[methyl], points[h], strict=True)]
        for a in mol.GetAtomWithIdx(methyl).GetNeighbors():
            if a.GetAtomicNum() == 1:
                i = a.GetIdx()
                points[i] = [u + v for u, v in zip(points[i], shift, strict=True)]
        points[methyl], points[h] = points[h], points[methyl]
    return dict(name=name, seed=seed, version=rdBase.rdkitVersion,
                atoms=[a.GetAtomicNum() for a in mol.GetAtoms()],
                bonds=[[b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble())] for b in mol.GetBonds()],
                points=points, original=descriptors(mol, points, False), mirror=descriptors(mol, points, True))


if __name__ == "__main__":
    for name, edges in DECORATIONS.items():
        seeds = (1, 2, 3, 8, 42, 117) if name == "symmetric-dimethyl" else (42, 117)
        for seed in seeds:
            print(json.dumps(sample(name, edges, seed), separators=(",", ":")))
    print(json.dumps(sample("inverted-dimethyl", DECORATIONS["symmetric-dimethyl"], 42, True), separators=(",", ":")))
