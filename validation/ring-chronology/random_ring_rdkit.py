"""Read the same ring inputs with RDKit CIPLabeler. Outputs TSV for the screen comparator."""

import argparse
import json
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from random_ring_screen import molfile, sites


def volume(a, b, c, d):
    """Exact oriented volume of four points on the integer input grid."""
    (ax, ay, az), (bx, by, bz), (cx, cy, cz) = [
        [value - origin for value, origin in zip(p, d, strict=True)] for p in (a, b, c)
    ]
    return ax * (by * cz - bz * cy) - ay * (bx * cz - bz * cx) + az * (bx * cy - by * cx)


def read(case, mirror, ligand_volumes, auxiliary_atom=None):
    mol = Chem.MolFromMolBlock(molfile(case, mirror), removeHs=False)
    if mol is None:
        raise ValueError(f"RDKit failed to read {case['name']}")
    Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
    if auxiliary_atom is not None and not 0 <= auxiliary_atom < mol.GetNumAtoms():
        raise ValueError(f"unknown auxiliary atom {auxiliary_atom} in {case['name']}")
    if ligand_volumes or auxiliary_atom is not None:
        tags = Chem.ChiralType
        for atom in mol.GetAtoms():
            assigned = atom.GetChiralTag() in (tags.CHI_TETRAHEDRAL_CW, tags.CHI_TETRAHEDRAL_CCW)
            if atom.GetIdx() != auxiliary_atom and not (ligand_volumes and assigned):
                continue
            neighbors = atom.GetNeighbors()
            if len(neighbors) != 4:
                raise ValueError("expected four explicit ligand coordinates")
            det = volume(*(case["points"][n.GetIdx()] for n in neighbors))
            if mirror:
                det = -det
            tag = tags.CHI_TETRAHEDRAL_CW if det < 0 else tags.CHI_TETRAHEDRAL_CCW
            atom.SetChiralTag(tag if det else tags.CHI_UNSPECIFIED)
    for obj in [*mol.GetAtoms(), *mol.GetBonds()]:
        if obj.HasProp("_CIPCode"):
            obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    objects = {i: mol.GetAtomWithIdx(i) for i in case["roots"]}
    for bond in mol.GetBonds():
        if bond.GetBondType() == Chem.BondType.DOUBLE:
            if "bond" in objects:
                raise ValueError("expected a single double bond")
            objects["bond"] = bond
    return {i: obj.GetProp("_CIPCode") if obj.HasProp("_CIPCode") else "-" for i, obj in objects.items()}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cases", type=Path)
    parser.add_argument("--ligand-volumes", action="store_true",
                        help="control local stereotags using four-ligand volumes in RDKit neighbour order")
    parser.add_argument("--rotate-bonds", type=int, default=0, metavar="N",
                        help="rotate the bond record order while preserving coordinates and atom IDs")
    parser.add_argument("--auxiliary-frame", nargs=2, metavar=("CASE", "ATOM"),
                        help="set this one atom's local 4-ligand orientation, including an untagged fork")
    args = parser.parse_args()
    Chem.SetUseLegacyStereoPerception(False)
    cases = [json.loads(line) for line in args.cases.read_text().splitlines()]
    target, atom = None, None
    if args.auxiliary_frame:
        target, idx = args.auxiliary_frame
        if sum(c["name"] == target for c in cases) != 1 or not idx.isdecimal():
            parser.error("--auxiliary-frame requires one matching case and a zero-based atom index")
        atom = int(idx)
    for case in cases:
        if args.rotate_bonds:
            bonds = case["bonds"]
            shift = args.rotate_bonds % len(bonds)
            case["bonds"] = bonds[shift:] + bonds[:shift]
        auxiliary = atom if case["name"] == target else None
        original = read(case, False, args.ligand_volumes, auxiliary)
        reflected = read(case, True, args.ligand_volumes, auxiliary)
        for i in sites(case):
            print(case["name"], i, original[i], reflected[i])


if __name__ == "__main__":
    main()
