"""Round-trip the two donor rings as coordinate-free AND groups in CXSMILES."""
import itertools
import json
import sys
from pathlib import Path

from rdkit import Chem, __version__
from check_bond_orientation import neighbors, prepared, read, samples
from check_donor_geometry import CW, CCW


def parse(text):
    params = Chem.SmilesParserParams()
    params.removeHs = False
    mol = Chem.MolFromSmiles(text, params)
    if mol is None or mol.GetNumConformers():
        raise ValueError("expected coordinate-free CXSMILES")
    return mol


def serialize(source, groups):
    mol = Chem.RWMol(source)
    mol.SetStereoGroups([Chem.CreateStereoGroup(Chem.StereoGroupType.STEREO_AND, mol, g) for g in groups])
    mol.RemoveAllConformers()
    Chem.SetDoubleBondNeighborDirections(mol)
    return Chem.MolToCXSmiles(mol)


def decode(text):
    mol = parse(text)
    axis, = (b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
    p, q = axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()
    a, x = axis.GetStereoAtoms()
    kinds = (Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS)
    if axis.GetStereo() not in kinds:
        raise ValueError("missing relative planar stereo")
    groups = [[v.GetIdx() for v in g.GetAtoms()] for g in mol.GetStereoGroups()]
    if any(g.GetGroupType() != Chem.StereoGroupType.STEREO_AND for g in mol.GetStereoGroups()):
        raise ValueError("wrong stereo group kind")
    ns = neighbors(mol)
    # Convert the two directional bond references to the first written exterior rays.
    first = [i for i in ns[p] if i != q][0], [i for i in ns[q] if i != p][0]
    cis = (axis.GetStereo() == kinds[0]) ^ (first[0] != a) ^ (first[1] != x)
    allowed = set()
    for flip in itertools.product((False, True), repeat=len(groups)):
        v = Chem.Mol(mol)
        for switch, group in zip(flip, groups, strict=True):
            if switch:
                for i in group:
                    if not v.GetAtomWithIdx(i).InvertChirality():
                        raise ValueError("missing invertible donor")
        allowed.add(read(v, p, q)[0])
    sites = []
    for group in groups:
        for i in group:
            tag = mol.GetAtomWithIdx(i).GetChiralTag()
            if tag not in (CW, CCW):
                raise ValueError("missing donor tag")
            sites.append(dict(atom=i, clockwise=tag == CW, rays=ns[i]))
    return dict(cxsmiles=text, allowed=sorted(allowed), cis=cis, p=p, q=q, groups=groups, sites=sites,
                atoms=[a.GetSymbol() for a in mol.GetAtoms()],
                bonds=[[b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble())] for b in mol.GetBonds()])


def export(out):
    total = 0
    with out.open("w") as stream:
        for family, seed, case in samples():
            if family not in ("shared", "bluebook"):
                continue
            for mirror in range(2):
                mol = prepared(case, bool(mirror))
                Chem.AssignStereochemistryFrom3D(mol)
                for joint in (True, False):
                    row = decode(serialize(mol, [[4, 9]] if joint else [[4], [9]]))
                    want = [case["jmol"][mirror]] if joint else ["E", "Z"]
                    if row["allowed"] != want or sorted(map(len, row["groups"])) != ([2] if joint else [1, 1]):
                        raise ValueError(f"group round-trip changed allowed labels at {family} {seed}")
                    print(json.dumps(dict(family=family, seed=seed, mirror=mirror, **row), separators=(",", ":")), file=stream)
                    total += 1
    if total != 32:
        raise ValueError("incomplete group replay")
    print("32 coordinate-free CXSMILES readings, 16 joint and 16 independent group pairs")


if __name__ == "__main__":
    if __version__ != "2025.09.6":
        raise ValueError("requires RDKit 2025.09.6")
    previous = Chem.GetUseLegacyStereoPerception()
    try:
        Chem.SetUseLegacyStereoPerception(False)
        export(Path(sys.argv[1]))
    finally:
        Chem.SetUseLegacyStereoPerception(previous)
