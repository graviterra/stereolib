"""Read the three alkene frames and four bridgehead configurations of a paired-hub triene."""

import argparse
from dataclasses import asdict, dataclass
from itertools import permutations, product
import json

import numpy as np
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from balanced_cage_stereo import diagonal_same_side


def _flip(value, sign):
    """Unspecified sites stay unspecified under a change of reference."""
    return -1 if value == -1 else value ^ sign


@dataclass(frozen=True, order=True)
class Configuration:
    arm_lengths: tuple
    bridgehead_hands: tuple
    alkene_frames: tuple

    def mirror(self):
        return canonical(self.arm_lengths, tuple(_flip(h, 1) for h in self.bridgehead_hands), self.alkene_frames)


def odd_order(order):
    return sum(a > b for i, a in enumerate(order) for b in order[i+1:]) % 2


def canonical(lengths, hands, frames):
    """Orbit under relabelling the three spokes, the two sides and the copies on each side."""
    readings = []
    for order in permutations(range(3)):
        odd = odd_order(order)
        for side, left, right in product(range(2), repeat=3):
            shape = tuple((lengths[i][side], lengths[i][1-side]) for i in order)
            pair = tuple(_flip(hands[2*s+j], odd) for s, flip in ((side, left), (1-side, right))
                         for j in (flip, 1-flip))
            bits = tuple(_flip(frames[i], left ^ right) for i in order)
            readings.append(Configuration(shape, pair, bits))
    return min(readings)


@dataclass
class Skeleton:
    hubs: tuple
    axes: list
    carriers: list
    lengths: list
    hub_neighbors: dict


def skeleton(mol):
    if len(Chem.GetMolFrags(mol)) != 1:
        raise ValueError("expected one connected triene")
    neighbors = {}
    for a in mol.GetAtoms():
        if a.GetFormalCharge() or a.GetNumRadicalElectrons() or a.GetAtomMapNum():
            raise ValueError("expected a neutral, unmapped hydrocarbon")
        if a.GetAtomicNum() == 1 and a.GetIsotope() == 0 and a.GetDegree() == 1:
            continue
        if a.GetAtomicNum() != 6 or a.GetTotalValence() != 4 or a.GetIsotope() not in (0, 13):
            raise ValueError("expected tetravalent carbon and ordinary hydrogen")
        neighbors[a.GetIdx()] = [n.GetIdx() for n in a.GetNeighbors() if n.GetAtomicNum() == 6]
    if any(b.GetBondType() not in (Chem.BondType.SINGLE, Chem.BondType.DOUBLE) for b in mol.GetBonds()):
        raise ValueError("unexpected bond order")
    bonds = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()
             if b.GetBondType() == Chem.BondType.DOUBLE]
    ends = {p for bond in bonds for p in bond}
    hubs = {a for a, ns in neighbors.items() if a not in ends and len(ns) == 3}
    if len(bonds) != 3 or len(ends) != 6 or len(hubs) != 4:
        raise ValueError("expected three separate C=C bonds and four bridgeheads")
    if any(len(ns) != (3 if a in ends or a in hubs else 2) for a, ns in neighbors.items()):
        raise ValueError("unexpected carbon branching")

    arms = {}
    twin_pairs = set()
    for p, q in bonds:
        for start, partner in ((p, q), (q, p)):
            paths = {}
            for first in neighbors[start]:
                if first == partner:
                    continue
                chain = [start, first]
                while chain[-1] not in hubs:
                    if chain[-1] in ends:
                        raise ValueError("arm reaches another alkene before a bridgehead")
                    a, b = neighbors[chain[-1]]
                    chain.append(b if a == chain[-2] else a)
                paths[chain[-1]] = chain
            if len(paths) != 2 or len({len(chain) for chain in paths.values()}) != 1:
                raise ValueError("each end needs two equal arms to distinct bridgeheads")
            twin_pairs.add(tuple(sorted(paths)))
            arms[start] = paths
    if len(twin_pairs) != 2 or len(set.union(*(set(pair) for pair in twin_pairs))) != 4:
        raise ValueError("expected two disjoint pairs of bridgeheads")
    sides = tuple(sorted(twin_pairs))
    axes, lengths, carriers = [], [], []
    hub_neighbors = {h: [] for h in hubs}
    for bond in bonds:
        ordered = sorted(bond, key=lambda p: tuple(sorted(arms[p])))
        if tuple(tuple(sorted(arms[p])) for p in ordered) != sides:
            raise ValueError("every spoke must join the two different sides")
        axes.append(ordered)
        lengths.append(tuple(len(next(iter(arms[p].values()))) - 1 for p in ordered))
        carriers.append(tuple(tuple(arms[p][h][1] for h in pair) for p, pair in zip(ordered, sides)))
        for p in ordered:
            for h, path in arms[p].items():
                hub_neighbors[h].append(path[-2])
    return Skeleton(sides, axes, carriers, lengths, hub_neighbors)


def _hands(mol, sk, *, partial=False):
    hands = []
    for pair in sk.hubs:
        for hub in pair:
            atom = mol.GetAtomWithIdx(hub)
            tag = atom.GetChiralTag()
            if partial and tag == Chem.ChiralType.CHI_UNSPECIFIED:
                hands.append(-1)
                continue
            if tag not in (Chem.ChiralType.CHI_TETRAHEDRAL_CCW, Chem.ChiralType.CHI_TETRAHEDRAL_CW):
                raise ValueError("expected four specified tetrahedral bridgeheads")
            local = sk.hub_neighbors[hub]
            order = [local.index(a.GetIdx()) if a.GetIdx() in local else 3 for a in atom.GetNeighbors()]
            hands.append(int(tag == Chem.ChiralType.CHI_TETRAHEDRAL_CCW) ^ odd_order(order))
    return tuple(hands)


def read_geometry(mol):
    if any(a.GetIsotope() for a in mol.GetAtoms()):
        raise ValueError("expected an unlabelled parent for the coordinate reading")
    sk = skeleton(mol)
    frames = tuple(int(not diagonal_same_side(mol, *axis, *arms)) for axis, arms in zip(sk.axes, sk.carriers))
    xyz = mol.GetConformer().GetPositions()
    hands = []
    for pair in sk.hubs:
        for hub in pair:
            hydrogens = [a.GetIdx() for a in mol.GetAtomWithIdx(hub).GetNeighbors() if a.GetAtomicNum() == 1]
            reference = hydrogens[0] if hydrogens else hub
            vectors = xyz[sk.hub_neighbors[hub]] - xyz[reference]
            scale = np.linalg.norm(vectors, axis=1).prod()
            volume = np.linalg.det(vectors)
            if not np.isfinite(volume) or not np.isfinite(scale) or abs(volume) <= 1e-8 * scale:
                raise ValueError("ambiguous bridgehead configuration")
            hands.append(int(volume > 0))
    return canonical(sk.lengths, hands, frames)


def read_tracer(mol):
    sk = skeleton(mol)
    labels = {a.GetIdx() for a in mol.GetAtoms() if a.GetIsotope() == 13}
    if len(labels) != 2 or any(len(labels.intersection(pair)) != 1 for pair in sk.hubs):
        raise ValueError("expected exactly one carbon-13 bridgehead on each side")
    oriented = Chem.Mol(mol)
    for b in oriented.GetBonds():
        if b.HasProp("_CIPCode"):
            b.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(oriented)
    switches = sum(pair[1] in labels for pair in sk.hubs) % 2
    frames = []
    for p, q in sk.axes:
        bond = oriented.GetBondBetweenAtoms(p, q)
        if not bond.HasProp("_CIPCode") or bond.GetProp("_CIPCode") not in ("E", "Z"):
            raise ValueError("expected isotope-resolved E/Z on every spoke")
        frames.append(int(bond.GetProp("_CIPCode") == "E") ^ switches)
    return canonical(sk.lengths, _hands(oriented, sk), frames)


def tracer_smiles(mol):
    """Return a doubly labelled tracer that round-trips to the measured parent configuration."""
    parent = read_geometry(mol)
    sk = skeleton(mol)
    strings = []
    for a, b in product(*sk.hubs):
        tracer = Chem.Mol(mol)
        for idx in (a, b):
            tracer.GetAtomWithIdx(idx).SetIsotope(13)
        Chem.RemoveStereochemistry(tracer)
        Chem.AssignStereochemistryFrom3D(tracer)
        value = Chem.MolToSmiles(Chem.RemoveHs(tracer))
        parsed = Chem.MolFromSmiles(value)
        if parsed is None or read_tracer(parsed) != parent:
            raise ValueError("the isotope tracer failed to reproduce the measured configuration")
        strings.append(value)
    return min(strings)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tracer-smiles", action="store_true", help="use doubly labelled isomeric SMILES")
    mode.add_argument("--write-tracer", action="store_true", help="write an isotope tracer for a 3D parent")
    parser.add_argument("inputs", nargs="+", help="3D SDF files, or SMILES with --tracer-smiles")
    args = parser.parse_args()
    for item in args.inputs:
        molecules = [Chem.MolFromSmiles(item)] if args.tracer_smiles else Chem.SDMolSupplier(item, removeHs=False)
        for i, mol in enumerate(molecules, 1):
            try:
                if mol is None:
                    raise ValueError("invalid molecule")
                if args.write_tracer:
                    print(tracer_smiles(mol))
                    continue
                result = read_tracer(mol) if args.tracer_smiles else read_geometry(mol)
                print(json.dumps(asdict(result)))
            except ValueError as error:
                parser.exit(1, f"{item}, record {i}: {error}\n")
