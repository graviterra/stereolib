"""Recover directional SMILES from Standard InChI for a paired-path ring or three-spoke cage.

Read the local directions before stereo cleanup. Ordinary import can erase them,
including for the two experimental [10.10]betweenanene configurations.
"""

import argparse
from dataclasses import asdict, dataclass
from itertools import product
import json
import re

from rdkit import Chem

from alkene_circuit_stereo import CircuitReading, paired_paths, read_circuits
from theta_alkene_stereo import Configuration, _hands, canonical, read_geometry, skeleton


def literal_molecule(text):
    """Read directional bonds before RDKit's stereogenicity cleanup."""
    params = Chem.SmilesParserParams()
    params.allowCXSMILES = False
    params.parseName = False
    params.sanitize = False
    params.removeHs = False
    mol = Chem.MolFromSmiles(text, params)
    if mol is None:
        raise ValueError("invalid directional SMILES")
    Chem.SanitizeMol(mol)
    Chem.SetBondStereoFromDirections(mol)
    return mol


def _layout(mol, *, partial=False):
    if any(a.GetIsotope() or a.GetAtomMapNum() for a in mol.GetAtoms()):
        raise ValueError("expected an unlabelled parent")
    try:
        axes, pairs = paired_paths(mol)
    except ValueError:
        sk = skeleton(mol)
        hands = _hands(mol, sk, partial=partial)
        return sk.axes, sk.carriers, lambda bits: canonical(sk.lengths, hands, bits), False
    ns = {}
    for a, b in pairs:
        ns[a[0]] = (a[1], b[1])
        ns[a[-1]] = (a[-2], b[-2])
    return axes, [(ns[p], ns[q]) for p, q in axes], lambda bits: CircuitReading(
        len(axes), 2 - sum(bits) % 2), True


def _direction(mol, end, ns, partial):
    signs = set()
    for position, carrier in enumerate(ns):
        bond = mol.GetBondBetweenAtoms(end, carrier)
        direction = bond.GetBondDir()
        if direction in (Chem.BondDir.ENDUPRIGHT, Chem.BondDir.ENDDOWNRIGHT):
            signs.add((direction == Chem.BondDir.ENDUPRIGHT) ^ (bond.GetBeginAtomIdx() == end) ^ position)
    if not signs and partial:
        return None
    if len(signs) != 1:
        raise ValueError("missing or contradictory alkene carrier directions")
    return signs.pop()


def read_parent(text, *, partial=False):
    mol = literal_molecule(text)
    axes, carriers, classify, circuit = _layout(mol, partial=partial)
    bits = []
    for (p, q), (left, right) in zip(axes, carriers, strict=True):
        a = _direction(mol, p, left, partial and not circuit)
        b = _direction(mol, q, right, partial and not circuit)
        bit = -1 if a is None or b is None else a ^ b
        # RDKit also converts the directional bonds to a local relation on two
        # reference atoms. Those atoms need not be the two first carriers here.
        axis = mol.GetBondBetweenAtoms(p, q)
        relation = axis.GetStereo()
        if bit >= 0:
            if relation not in (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS):
                raise ValueError("missing double-bond frame after directional read")
            x, y = axis.GetStereoAtoms()
            if axis.GetBeginAtomIdx() != p:
                x, y = y, x
            library_bit = (relation == Chem.BondStereo.STEREOTRANS) ^ (x != left[0]) ^ (y != right[0])
            if library_bit != bit:
                raise ValueError("carrier directions disagree with the parsed double-bond frame")
        bits.append(bit)
    return classify(bits)


@dataclass(frozen=True)
class Exchange:
    smiles: str
    configuration: CircuitReading | Configuration


def recover(inchi, *, partial=False):
    """Try the two circuit parities or the compatible cage frame patterns. Require exact re-export."""
    if not inchi.startswith("InChI=1S/"):
        raise ValueError("a full Standard InChI is required")
    mol = Chem.MolFromInchi(inchi)
    if mol is None:
        raise ValueError("invalid Standard InChI")
    axes, carriers, classify, circuit = _layout(mol, partial=partial)
    layer = next((part[1:] for part in inchi.split("/") if part.startswith("b")), "")
    entries = layer.split(",") if layer else []
    allow_missing = partial and not circuit
    if ((not allow_missing and len(entries) != len(axes)) or len(entries) > len(axes)
            or not all(re.fullmatch(r"[0-9]+-[0-9]+" + (r"[+?-]" if allow_missing else r"[+-]"), e)
                       for e in entries)):
        raise ValueError("expected a signed /b entry for each C=C")
    known = sum(e[-1] in "+-" for e in entries)
    if circuit:
        candidates = [(0,) * len(axes), (1,) + (0,) * (len(axes)-1)]
    else:
        alphabet = (-1, 0, 1) if allow_missing else (0, 1)
        candidates = (w for w in product(alphabet, repeat=len(axes)) if len(axes)-w.count(-1) == known)
    params = Chem.SmilesWriteParams()
    params.cleanStereo = False
    matches = {}
    for bits in candidates:
        candidate = Chem.Mol(mol)
        for bond in candidate.GetBonds():
            bond.SetBondDir(Chem.BondDir.NONE)
        for (p, q), (left, right), bit in zip(axes, carriers, bits, strict=True):
            bond = candidate.GetBondBetweenAtoms(p, q)
            if bit == -1:
                bond.SetStereo(Chem.BondStereo.STEREONONE)
                continue
            a, b = left[0], right[0]
            if bond.GetBeginAtomIdx() != p:
                a, b = b, a
            bond.SetStereoAtoms(a, b)
            bond.SetStereo(Chem.BondStereo.STEREOTRANS if bit else Chem.BondStereo.STEREOCIS)
        Chem.SetDoubleBondNeighborDirections(candidate)
        if Chem.MolToInchi(candidate) != inchi:
            continue
        state = classify(bits)
        text = Chem.MolToSmiles(candidate, params)
        if read_parent(text, partial=partial) != state or Chem.MolToInchi(literal_molecule(text)) != inchi:
            raise ValueError("directional SMILES did not reproduce the input configuration")
        matches[state] = min(text, matches.get(state, text))
    if len(matches) != 1:
        raise ValueError(f"expected exactly one matching configuration class, found {len(matches)}")
    state, text = matches.popitem()
    return Exchange(text, state)


def from_geometry(mol):
    if not mol.GetNumConformers() or not mol.GetConformer().Is3D():
        raise ValueError("expected 3D coordinates")
    parent = Chem.Mol(mol)
    Chem.RemoveStereochemistry(parent)
    Chem.AssignStereochemistryFrom3D(parent)
    _, _, _, circuit = _layout(parent)
    measurement = read_circuits(parent) if circuit else read_geometry(parent)
    result = recover(Chem.MolToInchi(parent))
    if result.configuration != measurement:
        raise ValueError("identifier does not reproduce measured geometry")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="full Standard InChI, directional SMILES, or a 3D SDF with --sdf")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--sdf", action="store_true", help="use the direct Standard InChI of one 3D record")
    mode.add_argument("--partial", action="store_true", help="allow unspecified bridgeheads and spokes in cage text (-1)")
    args = parser.parse_args()
    try:
        value = args.input
        if args.sdf:
            records = Chem.SDMolSupplier(value, removeHs=False)
            if len(records) != 1 or records[0] is None:
                raise ValueError("expected one 3D SDF record")
            result = from_geometry(records[0])
        else:
            result = (recover(value, partial=args.partial) if value.startswith("InChI=")
                      else read_parent(value, partial=args.partial))
        print(json.dumps(asdict(result)))
    except (OSError, ValueError) as exc:
        parser.exit(1, f"{exc}\n")
