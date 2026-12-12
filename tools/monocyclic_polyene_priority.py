"""Read all endocyclic C=C sites on one carbon ring with two or more disjoint double bonds.

Exterior ligands must be acyclic, connected through single bonds and contain
only neutral H/B/C/N/O/F/S/Cl/Br/I at the fixed valences 1/3/4/3/2/1/2/1/1/1.
Atomic numbers decide strictly under Rule 1a before isotope masses are needed.
Indices are zero-based after RDKit appends hydrogens. The descriptor is null
when no normalized planar geometry is supplied.

Let j be the distance from one focus end to the distal carbon of the next
double bond on the outward ring path. At sphere j the ring arm includes
the distal carbon's terminal duplicate. Until then all pendant-arm nodes
are real. If the rows have tied, both arms have the same element counts at
sphere j. A real occurrence of element z contributes valence(z)-1 outward
children, including bond copies; a duplicate contributes none. The carbon
duplicate therefore forces unequal next rows even if every earlier row
matched. Sphere j+1 is at most r-2m+3 for r ring sites and m double bonds.
The focus partner cannot occur before sphere r-1. If reached, it is in the
final observed layer, where real and duplicate carbon have the same Rule 1a label.
"""

import argparse
import json
from dataclasses import asdict, dataclass

from alkene_pairing_action import _check_records
from polycyclic_alkene_priority import DOUBLE, SINGLE, ST, _compare, _graph
from rdkit import Chem


@dataclass(frozen=True)
class End:
    atom: int
    ring_neighbor: int
    pendant_neighbor: int
    senior: int
    sphere: int
    horizon: int


@dataclass(frozen=True)
class Axis:
    bond_index: int
    ends: tuple[End, End]
    descriptor: str | None


def _bound(ring, index, direction, doubles):
    # Follow the ring away from the partner until reaching the distal atom of
    # the next double bond. Its duplicate carbon differs in its child row.
    n = len(ring)
    for j in range(1, n):
        edge = (ring[(index+(j-1)*direction) % n], ring[(index+j*direction) % n])
        if edge in doubles:
            return j+1
    raise ArithmeticError("missing second ring double bond")


def _compare_prefix(z, neighbors, doubles, root, ring_arm, pendant, limit):
    # Before the bound no path can return to root. No path can reach its
    # partner before the last observed layer. Thus no ring-closure expansion
    # is needed here. Multiple-bond copies are terminal at either end.
    labels = [z[ring_arm], z[pendant]]
    if labels[0] != labels[1]:
        return labels[0] > labels[1], 1
    edges = []
    nodes = [(root, ring_arm, 1), (root, pendant, 1)]
    for parent, atom, depth in nodes:
        children = []
        if atom is not None and depth < limit:
            for v in neighbors[atom]:
                if v != parent:
                    children.append(len(nodes))
                    nodes.append((atom, v, depth+1))
                    labels.append(z[v])
                if (atom, v) in doubles:
                    children.append(len(nodes))
                    nodes.append((atom, None, depth+1))
                    labels.append(z[v])
        edges.append(tuple(children))
    # This canonical comparison keeps each parent's ordered block intact and
    # pads missing children; sorting all atoms in a sphere would lose information.
    rule, order, sphere = _compare(labels, [0]*len(labels), edges, (0, 1), limit-1)
    if rule != "1a" or not 1 <= sphere <= limit:
        raise ArithmeticError("strict Rule 1a comparison did not resolve within its proven bound")
    return order > 0, sphere


def read(mol):
    """Return each input double-bond index with both selected ligands and its supplied geometry."""
    if (mol is None or Chem.GetMolSubstanceGroups(mol) or mol.HasProp("_molLinkNodes")
            or any(b.HasProp("_MolFileBondEndPts") or b.HasProp("_MolFileBondAttach")
                   for b in mol.GetBonds())):
        raise ValueError("expected one ordinary finite molecular graph")
    _check_records(mol, None)
    m, z, neighbors, _ = _graph(mol, allow_trigonal_boron=True)
    rings = m.GetRingInfo().AtomRings()
    if len(rings) != 1 or m.GetNumBonds() != m.GetNumAtoms():
        raise ValueError("expected exactly one simple carbon ring")
    ring = rings[0]
    index = {v: i for i, v in enumerate(ring)}
    if any(z[v] != 6 for v in ring):
        raise ValueError("all cycle atoms must be carbon")
    bonds = [b for b in m.GetBonds() if b.GetBondType() != SINGLE]
    axes = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in bonds]
    if (len(axes) < 2 or len({v for pair in axes for v in pair}) != 2*len(axes)
            or any(b.GetBondType() != DOUBLE or not b.IsInRing() for b in bonds)):
        raise ValueError("need at least two disjoint ring C=C bonds and only single bonds elsewhere")
    doubles = set(axes) | {(v, u) for u, v in axes}
    result = []
    for bond, pair in zip(bonds, axes, strict=True):
        ends = []
        for root, partner in (pair, pair[::-1]):
            i = index[root]
            direction = -1 if ring[(i+1) % len(ring)] == partner else 1
            ring_arm = ring[(i+direction) % len(ring)]
            pendant, = [v for v in neighbors[root] if v not in (partner, ring_arm)]
            limit = _bound(ring, i, direction, doubles)
            if limit > len(ring)-2*len(axes)+3:
                raise ArithmeticError("invalid ring-wide comparison bound")
            ring_wins, sphere = _compare_prefix(z, neighbors, doubles, root, ring_arm, pendant, limit)
            ends.append(End(root, ring_arm, pendant, ring_arm if ring_wins else pendant, sphere, limit))
        stereo = bond.GetStereo()
        descriptor = None
        if stereo not in (ST.STEREONONE, ST.STEREOANY):
            refs = bond.GetStereoAtoms()
            if len(refs) != 2 or any(v not in (e.ring_neighbor, e.pendant_neighbor)
                                     for e, v in zip(ends, refs)):
                raise ValueError("invalid double-bond stereo references")
            same = stereo in (ST.STEREOCIS, ST.STEREOZ)
            descriptor = "Z" if same ^ (refs[0] != ends[0].senior) ^ (refs[1] != ends[1].senior) else "E"
        result.append(Axis(bond.GetIdx(), tuple(ends), descriptor))
    return tuple(result)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    args = parser.parse_args()
    try:
        records = read(Chem.MolFromSmiles(args.smiles))
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps([asdict(site) for site in records]))


if __name__ == "__main__":
    main()
