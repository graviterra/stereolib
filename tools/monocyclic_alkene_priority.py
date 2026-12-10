"""Read independently rooted Rule 1a priorities on a saturated monocycle with one C=C.

The saturated dimethyl comparison preserves the first unequal sphere and
senior exterior ligand. Geometry comes from the supplied alkene record only.
Run with an isomeric SMILES. Atom numbers are zero-based, including RDKit's
appended explicit hydrogens. H/C/N/O/F/S/Cl/Br/I at ordinary fixed valence.
"""

import argparse
import json
from dataclasses import asdict, dataclass
from itertools import zip_longest

from rdkit import Chem
from unicyclic_constitutional_priority import _combine

VALENCE = {1: 1, 6: 4, 7: 3, 8: 2, 9: 1, 16: 2, 17: 1, 35: 1, 53: 1}
SINGLE, DOUBLE = Chem.BondType.SINGLE, Chem.BondType.DOUBLE
ST = Chem.BondStereo


@dataclass(frozen=True)
class End:
    atom: int
    ring_neighbor: int
    pendant_neighbor: int
    senior: int
    sphere: int


@dataclass(frozen=True)
class Reading:
    ring_size: int
    ends: tuple[End, End]
    descriptor: str | None


def _prepare(mol):
    if mol is None or not mol.GetNumAtoms() or len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("Expected one connected molecule")
    if any(
        a.HasQuery()
        or a.GetAtomicNum() not in VALENCE
        or a.GetFormalCharge()
        or a.GetNumRadicalElectrons()
        or a.GetIsAromatic()
        for a in mol.GetAtoms()
    ):
        raise ValueError("Unsupported element, charge, radical or aromatic atom")
    if any(
        b.HasQuery() or b.GetBondType() not in (SINGLE, DOUBLE) or b.GetIsAromatic()
        for b in mol.GetBonds()
    ):
        raise ValueError("Unsupported bond")
    if any(
        g.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
        for g in mol.GetStereoGroups()
    ):
        raise ValueError(
            "Enhanced relative or disjunctive stereo groups are unsupported"
        )
    m = Chem.Mol(mol)
    Chem.SanitizeMol(m)
    if any(a.GetIsAromatic() or a.GetNumRadicalElectrons() for a in m.GetAtoms()):
        raise ValueError("Unsupported aromatic atom or radical after sanitization")
    m = Chem.AddHs(m)
    doubles = [b for b in m.GetBonds() if b.GetBondType() == DOUBLE]
    if len(doubles) != 1 or m.GetNumBonds() != m.GetNumAtoms():
        raise ValueError("Expected one cycle and exactly one double bond")
    dbl = doubles[0]
    ends = (dbl.GetBeginAtomIdx(), dbl.GetEndAtomIdx())
    if not dbl.IsInRing() or any(m.GetAtomWithIdx(v).GetAtomicNum() != 6 for v in ends):
        raise ValueError("Expected an endocyclic C=C")
    if any(
        a.GetDegree() + int(a.GetIdx() in ends) != VALENCE[a.GetAtomicNum()]
        for a in m.GetAtoms()
    ):
        raise ValueError("Unsupported valence")
    return m, dbl, ends


def _prefix(m, root, first, limit):
    # On a saturated monocycle opened from a cyclic carbon the only repeated
    # atom is root. Stop expanding as soon as the proved horizon is reached.
    stack = [(root, first, 1, False)]
    values = []
    while stack:
        parent, v, depth, done = stack.pop()
        atom = m.GetAtomWithIdx(v)
        if depth == limit:
            values.append(((atom.GetAtomicNum(),),))
            continue
        if v == root:
            values.append(((6,), (0, 0, 0)))
            continue
        kids = tuple(n.GetIdx() for n in atom.GetNeighbors() if n.GetIdx() != parent)
        if kids and not done:
            stack.append((parent, v, depth, True))
            stack.extend((v, u, depth + 1, False) for u in reversed(kids))
        else:
            children = values[-len(kids) :] if kids else []
            if kids:
                del values[-len(kids) :]
            values.append(_combine(atom.GetAtomicNum(), children))
    (result,) = values
    return result


def read(mol):
    """Return known priorities and an E/Z letter only for supplied planar stereo.

    RDKit reads graph, stereo carrier IDs and relative geometry. Its CIP labeller
    is never called. The two endpoint IDs follow the double-bond record order.
    """
    m, dbl, axis = _prepare(mol)
    (ring,) = m.GetRingInfo().AtomRings()
    members = set(ring)
    sat = Chem.RWMol(m)
    bond = sat.GetBondWithIdx(dbl.GetIdx())
    bond.SetStereo(ST.STEREONONE)
    bond.SetBondType(SINGLE)
    for v in axis:
        me = sat.AddAtom(Chem.Atom(6))
        sat.AddBond(v, me, SINGLE)
    surrogate = sat.GetMol()
    Chem.SanitizeMol(surrogate)
    surrogate = Chem.AddHs(surrogate)
    ends = []
    for i, v in enumerate(axis):
        other = axis[1 - i]
        exterior = [
            a.GetIdx()
            for a in m.GetAtomWithIdx(v).GetNeighbors()
            if a.GetIdx() != other
        ]
        (arm,) = [u for u in exterior if u in members]
        (pendant,) = [u for u in exterior if u != arm]
        ring_key = _prefix(surrogate, v, arm, len(ring) + 1)
        pendant_key = _prefix(surrogate, v, pendant, len(ring) + 1)
        sphere = next(
            (
                j
                for j, (a, b) in enumerate(
                    zip_longest(ring_key, pendant_key, fillvalue=()), 1
                )
                if a != b
            ),
            None,
        )
        if sphere is None or sphere > len(ring) + 1:
            raise RuntimeError("Violated the strict priority bound")
        ends.append(
            End(v, arm, pendant, arm if ring_key > pendant_key else pendant, sphere)
        )
    descriptor = None
    stereo = dbl.GetStereo()
    if stereo in (ST.STEREOCIS, ST.STEREOZ, ST.STEREOTRANS, ST.STEREOE):
        carriers = tuple(dbl.GetStereoAtoms())
        if len(carriers) != 2 or any(
            k not in (e.ring_neighbor, e.pendant_neighbor)
            for e, k in zip(ends, carriers, strict=True)
        ):
            raise ValueError("Alkene stereo carriers do not match the endpoint frame")
        same = stereo in (ST.STEREOCIS, ST.STEREOZ)
        for e, k in zip(ends, carriers, strict=True):
            same ^= k != e.senior
        descriptor = "Z" if same else "E"
    elif stereo not in (ST.STEREONONE, ST.STEREOANY):
        raise ValueError("Unsupported bond stereochemistry")
    return Reading(len(ring), tuple(ends), descriptor)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smiles")
    args = parser.parse_args()
    try:
        result = read(Chem.MolFromSmiles(args.smiles))
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(asdict(result), indent=2))


if __name__ == "__main__":
    main()
