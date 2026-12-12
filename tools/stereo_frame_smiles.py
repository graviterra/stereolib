"""Write an ordinary isomeric SMILES representative of a frame-1 canonical record.

Requires the same RDKit and BLISS versions/settings as stereo_frame_key. Every
returned string is parsed and compared with the entire input canonical record.
"""
import argparse
import json
from functools import lru_cache

from rdkit import Chem

from coordination_frames import decode_coordination_frame, proper_site_permutations
from stereo_frame_key import BONDS, EVEN4, molecular_key

_COORD = {
    "SP": (Chem.ChiralType.CHI_SQUAREPLANAR, 3),
    "TB": (Chem.ChiralType.CHI_TRIGONALBIPYRAMIDAL, 20),
    "OH": (Chem.ChiralType.CHI_OCTAHEDRAL, 30),
}


def _orbit(row, group):
    return min(tuple(row[i] for i in p) for p in group)


def _atom_frame(mol, kind, owner, ports):
    atom = mol.GetAtomWithIdx(owner)
    neighbors = tuple(a.GetIdx() for a in atom.GetNeighbors())
    if kind == "TH":
        actual = neighbors + ((-1,) if len(neighbors) == 3 else ())
        if len(actual) != 4 or sorted(actual) != sorted(ports):
            raise ValueError("tetrahedral frame has incompatible ports")
        tag = (Chem.ChiralType.CHI_TETRAHEDRAL_CCW if _orbit(actual, EVEN4) == tuple(ports)
               else Chem.ChiralType.CHI_TETRAHEDRAL_CW)
        atom.SetChiralTag(tag)
    else:
        tag, limit = _COORD[kind]
        if sorted(neighbors) != sorted(ports):
            raise ValueError("coordination frame has incompatible ports")
        atom.SetChiralTag(tag)
        group = proper_site_permutations(kind)
        for value in range(1, limit+1):
            atom.SetUnsignedProp("_chiralPermutation", value)
            if _orbit(decode_coordination_frame(atom), group) == tuple(ports):
                return
        raise ValueError("invalid normalized coordination frame")


def _axis_frame(mol, ports):
    u, v, *sides = ports
    bond = mol.GetBondBetweenAtoms(u, v)
    if bond is None or bond.GetBondType() != Chem.BondType.DOUBLE:
        raise ValueError("double-bond frame requires an existing double bond")
    refs = []
    flip = False
    for center, partner, side in ((u, v, sides[:2]), (v, u, sides[2:])):
        actual = {a.GetIdx() for a in mol.GetAtomWithIdx(center).GetNeighbors()
                  if a.GetIdx() != partner}
        if actual != set(side) - {-1}:
            raise ValueError("double-bond frame has incompatible ports")
        # Prefer a heavy-atom reference as RDKit's output can suppress H.
        choices = [i for i in side if i != -1]
        ref = max(choices, key=lambda i: mol.GetAtomWithIdx(i).GetAtomicNum() != 1)
        refs.append(ref)
        flip ^= ref != side[0]
    if bond.GetBeginAtomIdx() != u:
        refs.reverse()
    bond.SetStereoAtoms(*refs)
    bond.SetStereo(Chem.BondStereo.STEREOTRANS if flip else Chem.BondStereo.STEREOCIS)


def _reconstruct(data):
    version, atoms, bonds, frames = data
    if version != "frame-1" or not isinstance(atoms, list) or not atoms:
        raise ValueError("expected a nonempty frame-1 record")
    mol = Chem.RWMol()
    for z, isotope, charge, radicals, aromatic in atoms:
        if (not 1 <= z <= 118 or isotope < 0 or radicals < 0 or aromatic not in (0, 1)
                or not all(type(v) is int for v in (z, isotope, charge, radicals, aromatic))):
            raise ValueError("invalid atom record")
        atom = Chem.Atom(z)
        atom.SetNoImplicit(True)
        atom.SetIsotope(isotope)
        atom.SetFormalCharge(charge)
        atom.SetNumRadicalElectrons(radicals)
        atom.SetIsAromatic(bool(aromatic))
        mol.AddAtom(atom)
    types = {str(t): t for t in BONDS}
    for kind, a, b in bonds:
        if (type(a) is not int or type(b) is not int or a == b or min(a, b) < 0
                or max(a, b) >= len(atoms) or mol.GetBondBetweenAtoms(a, b) is not None):
            raise ValueError("invalid bond endpoints")
        mol.AddBond(a, b, types[kind])
    Chem.SanitizeMol(mol)
    for kind, owner, ports in frames:
        if (not isinstance(ports, list) or any(type(p) is not int or not -1 <= p < len(atoms)
                                               for p in ports)):
            raise ValueError("invalid frame ports")
        if kind == "DB":
            if owner != -1 or len(ports) != 6 or min(ports[:2]) < 0:
                raise ValueError("invalid double-bond frame owner or endpoints")
            _axis_frame(mol, ports)
        elif kind == "TH" or kind in _COORD:
            if type(owner) is not int or not 0 <= owner < len(atoms):
                raise ValueError("invalid atom frame owner")
            _atom_frame(mol, kind, owner, ports)
        else:
            raise ValueError("unknown frame kind")
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


@lru_cache(maxsize=128)
def representative_from_key(record: str) -> str:
    """Return a deterministic ordinary SMILES reproducing this exact canonical record."""
    try:
        data = json.loads(record)
        mol = _reconstruct(data)
    except (TypeError, KeyError, IndexError, OverflowError, RuntimeError, ValueError) as exc:
        raise ValueError("invalid frame-1 record") from exc
    seen = set()
    # Try a hydrogen-suppressed serialization first. Explicit-H and alternate
    # first-atom traversals recover cases sensitive to RDKit's directional writer.
    candidates = [mol]
    try:
        candidates.insert(0, Chem.RemoveHs(mol))
    except (RuntimeError, ValueError):
        pass  # The original explicit-H graph is another valid writer input.
    for candidate in candidates:
        traversals = [(-1, True), (-1, False)]
        if len(Chem.GetMolFrags(candidate)) == 1:
            traversals.extend((i, False) for i in range(candidate.GetNumAtoms()))
        for root, canonical in traversals:
            try:
                text = Chem.MolToSmiles(candidate, canonical=canonical, rootedAtAtom=root,
                                        isomericSmiles=True)
            except (RuntimeError, ValueError):
                continue
            if text in seen:
                continue
            seen.add(text)
            try:
                if molecular_key(text) == record:
                    return text
            except (RuntimeError, ValueError):
                continue
    raise ValueError("no ordinary SMILES traversal reproduced this frame-1 record")


def representative_smiles(smiles: str) -> str:
    """Return a deterministic ordinary representative of the input SMILES's frame class."""
    return representative_from_key(molecular_key(smiles))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="ordinary SMILES, or frame-1 JSON if --from-key")
    parser.add_argument("--from-key", action="store_true")
    args = parser.parse_args()
    try:
        print((representative_from_key if args.from_key else representative_smiles)(args.input))
    except (RuntimeError, ValueError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
