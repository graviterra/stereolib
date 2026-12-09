"""Read K = L h1 h2 for two saturated carbocycles joined at their hydroxylated carbons.

L is the oriented linking number of the ring walks. At each junction h is the
sign of det(partner−O, forward−O, backward−O) using those same walks. Reversing
one walk changes both its h and L. Exchanging rings preserves K. Reflecting
changes all three signs and therefore reverses K. A nonzero K witnesses
chirality provided ring passage and inversion of either tetrahedron are excluded.

For ideal planar face addition to the parent alkene, K = -J for syn addition
and K = J for anti addition, where J is alkene_ring_linking.read's signed_link.
The C-C partner lies in opposite axial directions at the two ends. For same-side
forward carriers and same-face O addition, the two tetrahedral signs are thus
opposite. Reversing either forward carrier changes both the parent matching and
the corresponding tetrahedral sign; switching one addition face flips only the
latter. The sign convention for K is arbitrary. No reaction pathway or CIP
assignment is implied. Geometry is rounded to the nearest millionth of an angstrom.
"""

import argparse
import json
from dataclasses import asdict, dataclass
from math import isfinite

from alkene_ring_linking import (
    SingularProjection,
    cross,
    crossing_sum,
    dot,
    edges,
    embedded,
    sub,
)
from rdkit import Chem


def rings_and_oxygens(mol):
    """Validate the restricted molecular graph; find the walks and their OH oxygens."""
    carbon = {}
    oh = {}
    for bond in mol.GetBonds():
        if bond.GetBondType() != Chem.BondType.SINGLE:
            raise ValueError("expected exclusively single bonds")
    for atom in mol.GetAtoms():
        if (
            atom.GetFormalCharge()
            or atom.GetNumRadicalElectrons()
            or atom.GetAtomMapNum()
        ):
            raise ValueError("expected a neutral, closed-shell, unmapped diol")
        z = atom.GetAtomicNum()
        ns = list(atom.GetNeighbors())
        cs = [n.GetIdx() for n in ns if n.GetAtomicNum() == 6]
        if z == 6 and atom.GetTotalValence() == 4:
            carbon[atom.GetIdx()] = cs
        elif (
            z == 8
            and atom.GetTotalValence() == 2
            and len(cs) == 1
            and atom.GetTotalNumHs(includeNeighbors=True) == 1
        ):
            if cs[0] in oh:
                raise ValueError("expected one hydroxyl per junction")
            oh[cs[0]] = atom.GetIdx()
        elif z != 1 or len(ns) != 1 or ns[0].GetAtomicNum() not in (6, 8):
            raise ValueError(
                "expected only saturated carbons, two hydroxyls and hydrogens"
            )
    if len(oh) != 2:
        raise ValueError("expected two hydroxylated junctions")
    p, q = sorted(oh)
    if q not in carbon[p]:
        raise ValueError("expected a bond joining the hydroxylated carbons")
    carbon[p].remove(q)
    carbon[q].remove(p)
    if any(len(ns) != 2 for ns in carbon.values()):
        raise ValueError("expected two simple carbon rings")

    def walk(start):
        path = [start]
        prev, cur = start, min(carbon[start])
        while cur != start:
            path.append(cur)
            a, b = carbon[cur]
            prev, cur = cur, (a if b == prev else b)
        return tuple(path)

    left, right = walk(p), walk(q)
    if set(left) & set(right) or set(left + right) != set(carbon):
        raise ValueError("expected exactly two disjoint carbon rings")
    return left, right, oh[p], oh[q]


def tetra_sign(partner, forward, backward, oxygen):
    volume = dot(
        cross(sub(partner, oxygen), sub(forward, oxygen)), sub(backward, oxygen)
    )
    if not volume:
        raise ValueError("coplanar junction ligands")
    return 1 if volume > 0 else -1


def junction_sign(center, ligands):
    """Require a true tetrahedron containing the carbon strictly in its interior."""
    h = tetra_sign(*ligands)
    for i in range(4):
        if tetra_sign(*(*ligands[:i], center, *ligands[i + 1 :])) != h:
            raise ValueError("junction carbon outside its ligand tetrahedron")
    return h


@dataclass(frozen=True)
class Reading:
    ring_sizes: tuple[int, int]
    signed_link: int


def read(mol):
    if not mol.GetNumConformers() or not mol.GetConformer().Is3D():
        raise ValueError("a 3D conformer is required")
    pos = mol.GetConformer().GetPositions()
    if not all(isfinite(float(v)) for row in pos for v in row):
        raise ValueError("nonfinite coordinates")
    xyz = [tuple(round(float(v) * 1_000_000) for v in row) for row in pos]
    left, right, o, s = rings_and_oxygens(mol)
    p, q = left[0], right[0]
    embedded(xyz, [*edges(left), *edges(right), (p, q), (p, o), (q, s)])
    h1 = junction_sign(xyz[p], (xyz[q], xyz[left[1]], xyz[left[-1]], xyz[o]))
    h2 = junction_sign(xyz[q], (xyz[p], xyz[right[1]], xyz[right[-1]], xyz[s]))
    walks = tuple(tuple(xyz[i] for i in ring) for ring in (left, right))
    m, n = len(left), len(right)
    # The projection bound is the same as for the parent alkene reader.
    for k in range(8 * m * n + 2 * (m + n) + 1):
        try:
            twice = crossing_sum(*walks, (k, k * k))
        except SingularProjection:
            continue
        return Reading(tuple(sorted((m, n))), h1 * h2 * (twice // 2))
    raise ValueError("no regular projection found")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sdf", nargs="+")
    args = parser.parse_args()
    for path in args.sdf:
        for i, molecule in enumerate(Chem.SDMolSupplier(path, removeHs=False), 1):
            try:
                if molecule is None:
                    raise ValueError("invalid molecule")
                print(
                    json.dumps({"source": path, "record": i, **asdict(read(molecule))})
                )
            except ValueError as exc:
                parser.exit(1, f"{path}, record {i}: {exc}\n")
