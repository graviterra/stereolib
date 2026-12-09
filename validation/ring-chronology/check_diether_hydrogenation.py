"""Replay formal full hydrogenation of the two E,E diether links and their unlink control.

Default: validate the deposited GFN2-xTB endpoints and all 16 idealized face
choices for every parent. --prepare DIR regenerates the unrestrained MMFF94
starting structures there. It does not launch any quantum jobs.
"""

import argparse
import gzip
import hashlib
import re
import sys
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path

import numpy as np
from rdkit import Chem
from rdkit.Chem import AllChem, rdCIPLabeler, rdDetermineBonds, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import cross, dot, sub
from borromean_carbon_rings import ether_graph_triple
from check_whitehead_cleavage_embedding import verify

PARENTS = ROOT / "docs/papers/data/alkene-triple-link"
DATA = ROOT / "docs/papers/data/diether-hydrogenation"
SIGN = {"negative": -1, "positive": 1, "unlink": 0}
ASSIGNMENTS = ("RRRR", "RSRS")
HUBS = (18, 32, 42, 56)


def coords_from_xyz(m, p):
    xyz = Chem.MolFromXYZFile(str(p))
    assert [a.GetAtomicNum() for a in m.GetAtoms()] == [
        a.GetAtomicNum() for a in xyz.GetAtoms()
    ]
    out = Chem.Mol(m)
    out.RemoveAllConformers()
    out.AddConformer(xyz.GetConformer())
    return out


def load_parent(tag):
    base = PARENTS / f"diether-{tag}-24"
    m = Chem.SDMolSupplier(str(base.with_suffix(".sdf")), removeHs=False)[0]
    return coords_from_xyz(m, base.with_suffix(".xyz"))


def labels(m):
    Chem.RemoveStereochemistry(m)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    return {
        a.GetIdx(): a.GetProp("_CIPCode") for a in m.GetAtoms() if a.HasProp("_CIPCode")
    }


def geometric_codes(m):
    """Independent Sequence Rule 1a ordering specialized to this saturated skeleton."""
    c_adj = {
        a.GetIdx(): {b.GetIdx() for b in a.GetNeighbors() if b.GetAtomicNum() != 1}
        for a in m.GetAtoms()
        if a.GetAtomicNum() != 1
    }
    h0, h1, h2, h3 = HUBS
    partners = {h0: h1, h1: h0, h2: h3, h3: h2}
    for i, j in partners.items():
        c_adj[i].remove(j)
    assert all(len(ns) == 2 for ns in c_adj.values())
    xyz = [
        tuple(round(v * 1_000_000) for v in pt)
        for pt in m.GetConformer().GetPositions()
    ]

    def det(ids):
        a, b, c, d = (xyz[i] for i in ids)
        return dot(sub(a, d), cross(sub(b, d), sub(c, d)))

    result = {}
    for i in HUBS:
        (h,) = (
            a.GetIdx()
            for a in m.GetAtomWithIdx(i).GetNeighbors()
            if a.GetAtomicNum() == 1
        )
        a, b = sorted(c_adj[i])
        if i in (h0, h3):
            if m.GetAtomWithIdx(b).GetAtomicNum() == 8:
                a, b = b, a
            assert (
                m.GetAtomWithIdx(a).GetAtomicNum() == 8
                and m.GetAtomWithIdx(b).GetAtomicNum() == 6
            )
            ordered = (a, partners[i], b, h)
        else:
            other = h2 if i == h1 else h1

            def length(start, root=i, target=other):
                previous, current = root, start
                distance = 1
                while current != target:
                    (nxt,) = c_adj[current] - {previous}
                    previous, current = current, nxt
                    distance += 1
                return distance

            steps = tuple(map(length, (a, b)))
            assert sorted(steps) == [10, 14]
            if steps[0] > steps[1]:
                a, b = b, a
            ordered = (partners[i], a, b, h)
        volume = det(ordered)
        assert volume != 0
        # All four strict barycentric coordinates place the carbon in the tetrahedron.
        assert all(
            volume * det((*ordered[:j], i, *ordered[j + 1 :])) > 0 for j in range(4)
        )
        result[i] = "R" if volume < 0 else "S"
    return result


def faces(parent):
    """Use atom-ordered heavy-neighbour planes. Seed a tetrahedron on either face."""
    pairs = [
        (b.GetBeginAtomIdx(), b.GetEndAtomIdx())
        for b in parent.GetBonds()
        if b.GetBondType() == Chem.BondType.DOUBLE
    ]
    ids = [v for pair in pairs for v in pair]
    assert tuple(ids) == HUBS
    X = parent.GetConformer().GetPositions()
    normals = []
    for i in ids:
        nbrs = sorted(a.GetIdx() for a in parent.GetAtomWithIdx(i).GetNeighbors())
        a, b, c = X[nbrs]
        v = np.cross(b - a, c - a)
        normals.append(v / np.linalg.norm(v))
    seed = Chem.Mol(parent)
    Chem.RemoveStereochemistry(seed)
    rw = Chem.RWMol(seed)
    rw.RemoveAllConformers()
    for a, b in pairs:
        rw.GetBondBetweenAtoms(a, b).SetBondType(Chem.BondType.SINGLE)
    for a in ids:
        rw.AddBond(a, rw.AddAtom(Chem.Atom(1)), Chem.BondType.SINGLE)
    template = rw.GetMol()
    Chem.SanitizeMol(template)
    variants = {}
    for signs in product((-1, 1), repeat=4):
        m = Chem.Mol(template)
        delta = np.array(normals) * np.array(signs)[:, None]
        xyz = X.copy()
        xyz[ids] += 0.44 * delta
        coords = np.vstack((xyz, xyz[ids] + 1.09 * delta))
        c = Chem.Conformer(len(coords))
        c.Set3D(True)
        for i, v in enumerate(coords):
            c.SetAtomPosition(i, v)
        m.AddConformer(c)
        codes = labels(m)
        assert set(codes) == set(ids)
        local = "".join(codes[i] for i in ids)
        assert local not in variants
        cos = tuple(float(delta[i] @ delta[i + 1]) for i in (0, 2))
        variants[local] = (m, signs, cos)
    assert len(variants) == 16
    return variants


def prepare(m, folder):
    folder.mkdir(parents=True, exist_ok=True)
    props = AllChem.MMFFGetMoleculeProperties(m)
    for weight in (100, 20, 3, 0):
        ff = AllChem.MMFFGetMoleculeForceField(m, props, nonBondedThresh=100)
        if weight:
            for i in range(72):
                ff.MMFFAddPositionConstraint(i, 0.03, weight)
        assert ff.Minimize(maxIts=4000) == 0
        labels(m)
    Chem.MolToMolFile(m, str(folder / "start.sdf"))
    Chem.MolToXYZFile(m, str(folder / "start.xyz"))


def edges(m):
    return {
        tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in m.GetBonds()
    }


def sign(m, reverse=False):
    heavy = Chem.RemoveHs(m)
    xyz = [
        tuple(round(v * 1_000_000) for v in pt)
        for pt in heavy.GetConformer().GetPositions()
    ]
    return ether_graph_triple(
        xyz,
        [a.GetAtomicNum() for a in heavy.GetAtoms()],
        edges(heavy),
        reverse_ends=reverse,
    )


def exact_heavy(path):
    lines = path.read_text().splitlines()
    assert int(lines[0]) == len(lines) - 2
    return [
        tuple(map(Fraction, cols[1:]))
        for cols in (line.split() for line in lines[2:])
        if cols[0] in ("C", "O")
    ]


def motion(parent_file, product_file, bonds):
    raw = list(map(exact_heavy, (parent_file, product_file)))
    assert all(len(r) == 72 for r in raw)
    den = lcm(*(v.denominator for r in raw for pt in r for v in pt))
    a, b = [[tuple(int(v * den) for v in pt) for pt in r] for r in raw]
    assert verify(a, b, bonds) == 2701


def verify_model(tag, local, variant, parent):
    intended, _signs, cos = variant
    assert all((v > 0) == (local == "RSRS") and abs(v) > 0.7 for v in cos)
    base = DATA / f"{tag}-{local.lower()}"
    (record,) = Chem.SDMolSupplier(str(base.with_suffix(".sdf")), removeHs=False)
    full = coords_from_xyz(record, base.with_suffix(".xyz"))
    mmff = coords_from_xyz(intended, base.with_suffix(".start.xyz"))
    assert (
        np.max(
            np.abs(
                full.GetConformer().GetPositions()
                - record.GetConformer().GetPositions()
            )
        )
        < 5.01e-5
    )
    expected = edges(intended)
    assert len(expected) == 210 and expected == edges(record)
    assert all(b.GetBondType() == Chem.BondType.SINGLE for b in record.GetBonds())
    assert rdMolDescriptors.CalcMolFormula(record) == "C70H136O2"
    assert rdMolDescriptors.CalcMolFormula(parent) == "C70H132O2"
    assert expected - edges(parent) == {(h, 204 + j) for j, h in enumerate(HUBS)}
    assert not edges(parent) - expected
    inferred = Chem.MolFromXYZFile(str(base.with_suffix(".xyz")))
    rdDetermineBonds.DetermineConnectivity(inferred)
    assert edges(inferred) == expected
    orders = {
        tuple(sorted((int(a) - 1, int(b) - 1))): float(v)
        for a, b, v in (
            l.split() for l in base.with_suffix(".wbo").read_text().splitlines()
        )
    }
    assert set(orders) == expected
    geometries = (record, mmff, full)
    ids = set()
    for m in geometries:
        assert labels(m) == geometric_codes(m) == dict(zip(HUBS, local, strict=True))
        assert sign(m) == sign(m, True) == SIGN[tag]
        ids.add((Chem.MolToSmiles(Chem.RemoveHs(m)), Chem.MolToInchi(m)))
    assert len(ids) == 1
    mirror = Chem.Mol(full)
    conf = mirror.GetConformer()
    for i, (x, y, z) in enumerate(conf.GetPositions()):
        conf.SetAtomPosition(i, (-x, y, z))
    assert labels(mirror) == dict(
        zip(HUBS, local.translate(str.maketrans("RS", "SR")), strict=True)
    )
    assert sign(mirror) == SIGN[tag]  # odd-length triple invariant is mirror-even
    motion(
        PARENTS / f"diether-{tag}-24.xyz",
        base.with_suffix(".xyz"),
        edges(Chem.RemoveHs(parent)),
    )
    text = gzip.decompress(base.with_suffix(".opt.log.gz").read_bytes()).decode()
    assert (
        "GEOMETRY OPTIMIZATION CONVERGED" in text
        and "normal termination of xtb" in text
    )
    header = base.with_suffix(".xyz").read_text().splitlines()[1].split()
    energy, gradient = float(header[1]), float(header[3])
    assert (
        0 < gradient < 0.0008
        and abs(
            float(re.findall(r"\| TOTAL ENERGY\s+(-?[\d.]+) Eh", text)[-1]) - energy
        )
        < 2e-7
    )
    (identifiers,) = ids
    print(
        f"{tag:8s} {local}: {SIGN[tag]:+d}, {energy:.12f} Eh, gradient {gradient:.9f}, {Chem.InchiToInchiKey(identifiers[1])}"
    )
    return identifiers


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", type=Path)
    args = parser.parse_args()
    all_ids = {v: set() for v in ASSIGNMENTS}
    for tag, value in SIGN.items():
        p = load_parent(tag)
        variants = faces(p)
        assert sign(p) == value
        for local in ASSIGNMENTS:
            if args.prepare:
                prepare(variants[local][0], args.prepare / f"{tag}-{local.lower()}")
            else:
                all_ids[local].add(verify_model(tag, local, variants[local], p))
    if not args.prepare:
        assert all(len(ids) == 1 for ids in all_ids.values())
        assert all_ids["RRRR"] != all_ids["RSRS"]
        for entry in (DATA / "SHA256SUMS").read_text().splitlines():
            hash_, file = entry.split()
            assert hashlib.sha256((DATA / file).read_bytes()).hexdigest() == hash_
        print(
            "48 face placements, six saturated models, six exact heavy-graph motions; all passed."
        )


if __name__ == "__main__":
    main()
