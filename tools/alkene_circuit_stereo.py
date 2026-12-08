"""Count the circuits formed by following the same-side attachments around a cyclic polyalkene."""

import argparse
import json
from dataclasses import asdict, dataclass

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from balanced_cage_stereo import diagonal_same_side


@dataclass(frozen=True)
class CircuitReading:
    double_bonds: int
    same_side_circuits: int


def paired_paths(mol):
    """Remove the alkene bonds. Each remaining ring must consist of two equal carbon paths."""
    if len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("expected one connected molecule")
    singles = {}
    for atom in mol.GetAtoms():
        if atom.GetFormalCharge() or atom.GetNumRadicalElectrons():
            raise ValueError("expected a neutral closed-shell hydrocarbon")
        if atom.GetAtomicNum() == 1:
            if atom.GetDegree() != 1 or atom.GetNeighbors()[0].GetAtomicNum() != 6:
                raise ValueError("expected hydrogens attached to carbon")
        elif atom.GetAtomicNum() == 6 and atom.GetTotalValence() == 4:
            singles[atom.GetIdx()] = []
        else:
            raise ValueError("expected a tetravalent carbon skeleton")

    axes = []
    for bond in mol.GetBonds():
        p, q = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
        if p not in singles or q not in singles:
            continue
        if bond.GetBondType() == Chem.BondType.DOUBLE:
            axes.append((p, q))
        elif bond.GetBondType() == Chem.BondType.SINGLE:
            singles[p].append(q)
            singles[q].append(p)
        else:
            raise ValueError("unexpected bond order")
    ends = {end for axis in axes for end in axis}
    if not axes or len(ends) != 2 * len(axes) or any(len(v) != 2 for v in singles.values()):
        raise ValueError("expected disjoint C=C bonds joining saturated carbon rings")

    def trace(start, first):
        path = [start, first]
        while path[-1] not in ends:
            a, b = singles[path[-1]]
            path.append(b if path[-2] == a else a)
        return path

    visited = set()
    pairs = []
    for p in sorted(ends):
        if p in visited:
            continue
        first, second = (trace(p, neighbor) for neighbor in singles[p])
        q = first[-1]
        if q == p or q != second[-1] or len(first) != len(second):
            raise ValueError("expected two equal paths to the same distinct alkene carbon")
        visited.update((p, q))
        pairs.append((first, second))
    return axes, pairs


def read_circuits(mol):
    """Splice same-side alkene attachments and count the resulting closed walks."""
    axes, pairs = paired_paths(mol)
    across_path = {}
    carriers = {}
    for first, second in pairs:
        carriers[first[0]] = (first[1], second[1])
        carriers[first[-1]] = (first[-2], second[-2])
        for path in (first, second):
            start = (path[0], path[1])
            end = (path[-1], path[-2])
            across_path[start] = end
            across_path[end] = start
    across_bond = {}
    for p, q in axes:
        left, right = carriers[p], carriers[q]
        if not diagonal_same_side(mol, p, q, left, right):
            right = right[::-1]
        for a, b in zip(left, right, strict=True):
            across_bond[p, a] = (q, b)
            across_bond[q, b] = (p, a)

    remaining = set(across_path)
    circuits = 0
    while remaining:
        circuits += 1
        current = next(iter(remaining))
        while current in remaining:
            remaining.remove(current)
            other = across_path[current]
            remaining.remove(other)
            current = across_bond[other]
    return CircuitReading(len(axes), circuits)


def read_isotope_codes(mol):
    """Recover the parent circuit count from isotope-resolved E/Z, without coordinates."""
    axes, pairs = paired_paths(mol)
    carbons = [a.GetIsotope() for a in mol.GetAtoms() if a.GetAtomicNum() == 6]
    if (set(carbons) - {0, 12, 13} or {0, 12} <= set(carbons)
            or any(a.GetIsotope() for a in mol.GetAtoms() if a.GetAtomicNum() == 1)
            or any(mol.GetAtomWithIdx(i).GetIsotope() == 13 for axis in axes for i in axis)):
        raise ValueError("expected interior 13C labels on a uniform light-carbon background")
    reversals = 0
    for paths in pairs:
        a, b = (tuple(mol.GetAtomWithIdx(i).GetIsotope() == 13 for i in path[1:-1])
                for path in paths)
        if a == b:
            raise ValueError("each pair needs distinct isotope patterns to read all alkene ends")
        reversals += (a > b) != (a[::-1] > b[::-1])

    labelled = Chem.Mol(mol)
    for bond in labelled.GetBonds():
        if bond.HasProp("_CIPCode"):
            bond.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(labelled)
    e_count = 0
    for p, q in axes:
        bond = labelled.GetBondBetweenAtoms(p, q)
        if not bond.HasProp("_CIPCode") or bond.GetProp("_CIPCode") not in ("E", "Z"):
            raise ValueError("expected specified E/Z at every alkene")
        e_count += bond.GetProp("_CIPCode") == "E"
    return CircuitReading(len(axes), 2 - (e_count + reversals) % 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--isotope-smiles", action="store_true", help="read isotope-resolved isomeric SMILES")
    parser.add_argument("inputs", nargs="+", help="3D SDF paths, or SMILES strings with --isotope-smiles")
    args = parser.parse_args()
    for item in args.inputs:
        if args.isotope_smiles:
            molecules = [Chem.MolFromSmiles(item)]
            read = read_isotope_codes
        else:
            molecules = Chem.SDMolSupplier(item, removeHs=False)
            read = read_circuits
        for i, mol in enumerate(molecules, 1):
            if mol is None:
                parser.exit(1, f"{item}, record {i}: invalid molecule\n")
            try:
                print(json.dumps(asdict(read(mol))))
            except ValueError as error:
                parser.exit(1, f"{item}, record {i}: {error}\n")
