"""Construct polygonal alkene embeddings of one equal-ring constitution with prescribed linking.

These are topological models in arbitrary length units. The exported SDF encodes
the traced graph and a schematic conformation, not an optimized molecular geometry.
"""
import argparse
from pathlib import Path

from rdkit import Chem


def carbon_walk(capacity, turns, side):
    """One of the two ring walks. Both traverse the stacked braid upward."""
    if capacity < 0 or abs(turns) > capacity or side not in (-1, 1):
        raise ValueError("require capacity >= |turns| and side ±1")
    s = side
    walk = [(5*s, -10, 0), (8*s, -5, 0), (5*s, 0, 0)]
    for j in range(2*capacity):
        y = 15*j
        if j < 2*abs(turns):
            z = -5*s if turns > 0 else 5*s
            walk.extend(((5*s, y+5, z), (-5*s, y+10, z), (-5*s, y+15, 0)))
            s = -s
        else:
            walk.extend(((5*s, y+5, 5), (5*s, y+10, -5), (5*s, y+15, 0)))
    assert s == side
    walk.append((14*s, 30*capacity+5, 0))
    for j in range(6*capacity+1, -4, -1):
        walk.append(((20+(j%2))*s, 5*j, 0))
    walk.append((8*s, -15, 0))
    return walk


def molecule(capacity, turns, descriptor=None):
    """Build an unlabelled model, or put one 13C at each hub's E/Z-defining ring arm."""
    if descriptor not in (None, "E", "Z"):
        raise ValueError("descriptor must be E, Z or None")
    left, right = (carbon_walk(capacity, turns, s) for s in (-1, 1))
    n = len(left)
    graph = Chem.RWMol()
    for _ in left+right:
        graph.AddAtom(Chem.Atom(6))
    for base in (0, n):
        for i in range(n):
            graph.AddBond(base+i, base+(i+1)%n, Chem.BondType.SINGLE)
    graph.AddBond(0, n, Chem.BondType.DOUBLE)
    if descriptor:
        graph.GetAtomWithIdx(1).SetIsotope(13)
        graph.GetAtomWithIdx(n+(1 if descriptor == "Z" else n-1)).SetIsotope(13)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    conf = Chem.Conformer(2*n)
    conf.Set3D(True)
    for i, pt in enumerate(left+right):
        conf.SetAtomPosition(i, tuple(0.14*v for v in pt))
    mol.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(mol)
    mol.SetProp("_Name", f"Polygonal ring model, {n}+{n} carbons, turns {turns:+}, arbitrary length scale")
    return mol


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("capacity", type=int)
    parser.add_argument("turns", type=int)
    parser.add_argument("sdf", type=Path)
    parser.add_argument("--descriptor", choices=("E", "Z"))
    args = parser.parse_args()
    Chem.MolToMolFile(molecule(args.capacity, args.turns, args.descriptor), str(args.sdf))
