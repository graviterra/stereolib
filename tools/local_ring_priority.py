"""Conservative Rule 1a certificate before a path revisits an atom.

Counts distance in bonds from each explicitly tagged carbon. Only neutral,
saturated, ordinary-isotope H/C/O/F/Cl/Br/I graphs are admitted.
"""

from dataclasses import dataclass

from rdkit import Chem
from rooted_occurrence_certificate import CCW, CW, UNSPEC, VALENCE, Witness
from unicyclic_constitutional_priority import _combine


@dataclass(frozen=True)
class LocalReading:
    witness: Witness
    radius: int
    letter: str


class _Return(Exception):
    """A path would visit an atom for the second time."""


def readings(mol, max_radius=6):
    """Return {tagged atom: first certified reading or None} in input numbering.

    None means only that this sufficient test stopped. The method never consumes
    input CIP letters. Remove stereotags only if those sites are not of interest.
    """
    if type(max_radius) is not int or not 1 <= max_radius <= 12:
        raise ValueError("Choose a search radius between 1 and 12 bonds")
    if mol is None or not mol.GetNumAtoms() or len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("Expected a connected molecular graph")
    if any(
        g.GetGroupType() != Chem.StereoGroupType.STEREO_ABSOLUTE
        for g in mol.GetStereoGroups()
    ):
        raise ValueError("Only absolute stereochemistry is supported")
    if any(
        b.HasQuery()
        or b.GetIsAromatic()
        or b.GetBondType() != Chem.BondType.SINGLE
        or b.GetStereo() != Chem.BondStereo.STEREONONE
        for b in mol.GetBonds()
    ):
        raise ValueError("Expected only ordinary single bonds")
    for a in mol.GetAtoms():
        if (
            a.HasQuery()
            or a.GetAtomicNum() not in VALENCE
            or a.GetIsotope()
            or a.GetFormalCharge()
            or a.GetNumRadicalElectrons()
            or a.GetIsAromatic()
            or a.GetChiralTag() not in (UNSPEC, CW, CCW)
            or (a.GetChiralTag() != UNSPEC and a.GetAtomicNum() != 6)
        ):
            raise ValueError("Unsupported atom or stereochemistry")
    m = Chem.Mol(mol)
    Chem.SanitizeMol(m)
    m = Chem.AddHs(m)
    z = tuple(a.GetAtomicNum() for a in m.GetAtoms())
    adj = tuple(tuple(b.GetIdx() for b in a.GetNeighbors()) for a in m.GetAtoms())
    if any(len(ns) != VALENCE[el] for el, ns in zip(z, adj, strict=True)):
        raise ValueError("Unsupported valence")

    def key(v, parent, ancestors, depth):
        if v in ancestors:
            raise _Return
        if depth == 1:
            return ((z[v],),)
        return _combine(
            z[v], [key(w, v, ancestors | {v}, depth - 1) for w in adj[v] if w != parent]
        )

    out = {}
    for a in m.GetAtoms():
        if a.GetChiralTag() == UNSPEC:
            continue
        v = a.GetIdx()
        out[v] = None
        for r in range(1, max_radius + 1):
            try:
                keys = {w: key(w, v, {v}, r) for w in adj[v]}
            except _Return:
                break
            if len(set(keys.values())) == 4:
                order = tuple(sorted(adj[v], key=keys.__getitem__, reverse=True))
                witness = Witness(v, (v,), adj[v], order)
                letter = "R" if (a.GetChiralTag() == CW) ^ witness.odd else "S"
                out[v] = LocalReading(witness, r, letter)
                break
    return out
