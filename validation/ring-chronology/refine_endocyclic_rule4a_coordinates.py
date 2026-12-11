"""Reproduce the 12 restrained endocyclic Rule 4a coordinate pairs with RDKit 2025.09.6.

The input is an ordinary V2000 SDF with each carbon-labelled molecule followed by its
hydrogen-labelled partner. Each pair starts from identical explicit-H coordinates.
Only the carbon-labelled member undergoes optimization. Both members receive the
same refined coordinates and must retain their respective complete CIP assignments.
"""
import argparse
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem, rdCIPLabeler, rdMolTransforms


def labels(mol):
    """Capture every atom and bond label, including pseudoasymmetric centres."""
    mol = Chem.Mol(mol)
    for site in (*mol.GetAtoms(), *mol.GetBonds()):
        if site.HasProp("_CIPCode"):
            site.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return tuple(tuple(site.GetProp("_CIPCode") if site.HasProp("_CIPCode") else ""
                       for site in sites) for sites in (mol.GetAtoms(), mol.GetBonds()))


def alkene_torsions(mol):
    """Identify the four cross-double-bond torsions in reproducible atom order."""
    double, = (bond for bond in mol.GetBonds() if bond.GetBondType() == Chem.BondType.DOUBLE)
    ends = sorted((double.GetBeginAtom(), double.GetEndAtom()), key=lambda a: a.GetIdx())
    left, right = (a.GetIdx() for a in ends)
    left_rays = sorted(a.GetIdx() for a in ends[0].GetNeighbors() if a.GetIdx() != right)
    right_rays = sorted(a.GetIdx() for a in ends[1].GetNeighbors() if a.GetIdx() != left)
    if len(left_rays) != 2 or len(right_rays) != 2:
        raise ValueError("Expected two explicit substituents at each alkene endpoint.")
    return [(i, left, right, j) for i, j in product(left_rays, right_rays)]


def add_restraints(field, mol, start, torsions, soften_contacts):
    for indices in torsions:
        angle = rdMolTransforms.GetDihedralDeg(start, *indices)
        target = 0 if abs(angle) < 90 else 180
        field.MMFFAddTorsionConstraint(*indices, False, target - 2, target + 2, 0.4)

    # Each set of three neighbours defines an improper dihedral at a CH centre.
    # Preserve its sign with a broad permitted interval on the corresponding side.
    for centre in mol.GetAtoms():
        neighbours = tuple(centre.GetNeighbors())
        if len(neighbours) != 4 or sum(a.GetAtomicNum() == 6 for a in neighbours) != 3:
            continue
        for a, b, c in combinations(neighbours, 3):
            indices = (a.GetIdx(), centre.GetIdx(), b.GetIdx(), c.GetIdx())
            angle = rdMolTransforms.GetDihedralDeg(start, *indices)
            lower, upper = (45, 160) if angle > 0 else (-160, -45)
            field.MMFFAddTorsionConstraint(*indices, False, lower, upper, 0.5)

    if soften_contacts:
        xyz = mol.GetConformer().GetPositions()
        distance = np.linalg.norm(xyz[:, None] - xyz[None, :], axis=-1)
        topology = Chem.GetDistanceMatrix(mol)
        for i, j in zip(*np.where(np.triu((distance < 4) & (topology > 2), 1))):
            i, j = int(i), int(j)
            carbons = sum(mol.GetAtomWithIdx(k).GetAtomicNum() == 6 for k in (i, j))
            field.MMFFAddDistanceConstraint(i, j, False, 1.95 + 0.45 * carbons, 80, 8)
    field.Initialize()


def geometry_passes(mol, torsions):
    xyz = mol.GetConformer().GetPositions()
    distance = np.linalg.norm(xyz[:, None] - xyz[None, :], axis=-1)
    if distance[Chem.GetDistanceMatrix(mol) > 2].min() <= 1.65:
        return False
    for i, left, right, j in torsions:
        axis = xyz[right] - xyz[left]
        axis /= np.linalg.norm(axis)
        u, v = xyz[i] - xyz[left], xyz[j] - xyz[right]
        u -= axis * (axis @ u)
        v -= axis * (axis @ v)
        cosine = (u / np.linalg.norm(u)) @ (v / np.linalg.norm(v))
        if not abs(cosine) > 0.96:
            return False
    return True


def coordinate_block(mol, conf):
    copy = Chem.Mol(mol)
    copy.RemoveAllConformers()
    copy.AddConformer(conf)
    Chem.RemoveStereochemistry(copy)
    lines = Chem.MolToMolBlock(copy).splitlines()
    bond_start = 4 + copy.GetNumAtoms()
    for i in range(4, bond_start):
        lines[i] = lines[i][:39] + "  0" + lines[i][42:]
    for i in range(bond_start, bond_start + copy.GetNumBonds()):
        lines[i] = lines[i][:9] + "  0" + lines[i][12:]
    return "\n".join(lines) + "\n"


def refine_pair(carbon, hydrogen):
    name = carbon.GetProp("_Name")
    if not name.endswith("-C") or hydrogen.GetProp("_Name") != name[:-2] + "-H":
        raise ValueError(f"Expected matching C/H records at {name!r}.")
    if not np.array_equal(carbon.GetConformer().GetPositions(), hydrogen.GetConformer().GetPositions()):
        raise ValueError(f"The starting coordinates differ in {name!r}.")
    starting_labels = [labels(mol) for mol in (carbon, hydrogen)]
    working = Chem.Mol(carbon)
    properties = AllChem.MMFFGetMoleculeProperties(working)
    torsions = alkene_torsions(working)
    # A first, soft repulsion resolves overlaps introduced by rigid grafting.
    # Rebuild the full MMFF94 field for up to two rounds at the new coordinates.
    for phase in range(3):
        properties.SetMMFFVdWTerm(phase != 0)
        field = AllChem.MMFFGetMoleculeForceField(working, properties, nonBondedThresh=100.0)
        add_restraints(field, working, carbon.GetConformer(), torsions, soften_contacts=phase == 0)
        field.Minimize(maxIts=2500, forceTol=0.004, energyTol=0.00002)
        if phase and geometry_passes(working, torsions):
            blocks = [coordinate_block(mol, working.GetConformer()) for mol in (carbon, hydrogen)]
            observed = [labels(Chem.MolFromMolBlock(block, removeHs=False)) for block in blocks]
            if observed == starting_labels:
                return "".join(block + "$$$$\n" for block in blocks)
    raise ValueError(f"Unable to refine {name!r} while retaining its complete label vectors.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--starting-sdf", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    if rdBase.rdkitVersion != "2025.09.6":
        parser.error("This coordinate replay requires RDKit 2025.09.6.")
    records = list(Chem.SDMolSupplier(str(args.starting_sdf), removeHs=False))
    if len(records) != 24 or any(mol is None for mol in records):
        parser.error("Expected 24 readable molecules in 12 consecutive C/H pairs.")
    result = "".join(refine_pair(c, h) for c, h in zip(records[::2], records[1::2])).encode("ascii")
    args.output.write_bytes(result)
    print(f"{sha256(result).hexdigest()}  {args.output}")


if __name__ == "__main__":
    main()
