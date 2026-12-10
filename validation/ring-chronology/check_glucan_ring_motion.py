"""Exact empty-disk tests and stereochemical controls on five deposited glucan geometries."""

import json
import sys
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import cross, dot, embedded, sub
from glucopyranose_tree_cip import descriptors
from short_ring_motion_name import hexagon_class

DATA = ROOT / "docs/papers/data/glucan-ring-motion"


def det(a, b, c, d):
    return dot(sub(b, a), cross(sub(c, a), sub(d, a)))


def facets(hull):
    planes = set()
    for a, b, c in combinations(hull, 3):
        normal = cross(sub(b, a), sub(c, a))
        if not any(normal):
            continue
        off = dot(a, normal)
        sides = [dot(v, normal) - off for v in hull]
        if max(sides) <= 0 and min(sides) < 0:
            planes.add((normal, off))
        if min(sides) >= 0 and max(sides) > 0:
            planes.add((tuple(-v for v in normal), -off))
    assert planes and any(det(*q) for q in combinations(hull, 4))
    return planes


def clip(planes, a, b):
    """Closed interval where the segment is in the convex hull, or None."""
    lo, hi = Fraction(0), Fraction(1)
    for n, k in planes:
        x, y = dot(n, a) - k, dot(n, b) - k
        if min(x, y) > 0:
            return None
        if x > 0:
            lo = max(lo, Fraction(x, x - y))
        if y > 0:
            hi = min(hi, Fraction(x, x - y))
        if hi < lo:
            return None
    return lo, hi


def separates(a, b, normals):
    for n in normals:
        if not any(n):
            continue
        x, y = [dot(n, p) for p in a], [dot(n, p) for p in b]
        if max(x) < min(y) or max(y) < min(x):
            return True
    return False


def disks(xyz, rings, edges):
    hulls = [tuple(xyz[i] for i in ring) for ring in rings]
    planes = [facets(h) for h in hulls]
    for (h, ph), (k, pk) in combinations(zip(hulls, planes), 2):
        if separates(h, k, (n for n, _ in ph | pk)):
            continue
        assert separates(
            h,
            k,
            (
                cross(sub(x, y), sub(w, z))
                for x, y in combinations(h, 2)
                for w, z in combinations(k, 2)
            ),
        ), "ring hulls not separated"
    for r, h, ph in zip(rings, hulls, planes):
        # Strict convexity of a projection in ring order gives a spanning disk:
        # cone to the barycentre. Projected triangles tile a convex hexagon.
        candidates = [
            cross(sub(h[(i + 2) % 6], h[i]), sub(h[(i + 4) % 6], h[i]))
            for i in range(6)
        ]

        def convex(n, h=h):
            signs = [
                dot(n, cross(sub(h[(i + 1) % 6], h[i]), sub(h[j], h[i])))
                for i in range(6)
                for j in range(6)
                if j not in (i, (i + 1) % 6)
            ]
            return min(signs) > 0 or max(signs) < 0

        assert any(convex(n) for n in candidates)
        assert hexagon_class(h) == ("unknot", 0)
        for i, j in edges:
            if i in r and j in r:
                continue
            interval = clip(ph, xyz[i], xyz[j])
            expect = (0, 0) if i in r else (1, 1) if j in r else None
            assert interval == expect, (r, i, j, interval, expect)


def core(edges, n):
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    q = deque(i for i, v in enumerate(adj) if len(v) < 2)
    while q:
        i = q.popleft()
        for j in tuple(adj[i]):
            adj[j].remove(i)
            adj[i].remove(j)
            if len(adj[j]) == 1:
                q.append(j)
    return {i for i, v in enumerate(adj) if v}


def codes(m):
    for a in m.GetAtoms():
        if a.HasProp("_CIPCode"):
            a.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    return {
        a.GetIdx(): a.GetProp("_CIPCode") for a in m.GetAtoms() if a.HasProp("_CIPCode")
    }


def check(stem, alternate=False):
    meta = json.loads((DATA / (stem + ".json")).read_text())
    filename = stem + ("-b" if alternate else "") + ".sdf"
    lines = (DATA / filename).read_text().splitlines()
    mol = Chem.MolFromMolFile(str(DATA / filename), removeHs=False)
    n = mol.GetNumAtoms()
    edges = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in mol.GetBonds()]
    xyz = [
        tuple(Fraction(row[k : k + 10].strip()) * 10000 for k in (0, 10, 20))
        for row in lines[4 : 4 + n]
    ]
    assert all(q.denominator == 1 for p in xyz for q in p)
    xyz = [tuple(map(int, p)) for p in xyz]
    assert len(set(xyz)) == n
    embedded(xyz, edges)
    mapping = {tuple(k): i for i, k in enumerate(meta["residue_and_monomer_atom"])}
    size = len(meta["links"]) + 1
    rings = [[mapping[r, a] for a in (5, 4, 3, 2, 1, 6)] for r in range(size)]
    for child, (par, pos) in enumerate(meta["links"], 1):
        assert mol.GetBondBetweenAtoms(
            mapping[child, 7], mapping[par, {4: 2, 6: 0}[pos]]
        )
    for ring in rings:
        assert len(set(ring)) == 6 and {
            frozenset((i, j)) for i, j in edges if i in ring and j in ring
        } == {frozenset((i, j)) for i, j in zip(ring, ring[1:] + ring[:1])}
    disks(xyz, rings, edges)
    # The expected stereograph comes independently from the constructed isomeric SMILES.
    tagged = Chem.MolFromSmiles(meta["canonical_smiles"])
    heavy = Chem.RemoveHs(mol)
    assert Chem.MolToSmiles(heavy) == Chem.MolToSmiles(tagged)
    measured = Chem.Mol(mol)
    Chem.RemoveStereochemistry(measured)
    Chem.AssignStereochemistryFrom3D(measured, replaceExistingTags=True)
    labels = codes(measured)
    assert Chem.MolToSmiles(Chem.RemoveHs(measured)) == Chem.MolToSmiles(tagged)
    assert set(labels) == {mapping[r, a] for r in range(size) for a in range(1, 6)}
    words = [
        "".join(labels[mapping[r, 6 - j]] for j in range(1, 6)) for r in range(size)
    ]
    assert words == descriptors(meta["links"])
    if stem == "branched-12":
        linear = descriptors([(i, 4) for i in range(11)])
        assert [
            (r + 1, j + 1, a, b)
            for r, (u, v) in enumerate(zip(linear, words))
            for j, (a, b) in enumerate(zip(u, v))
            if a != b
        ] == [(8, 3, "R", "S"), (9, 1, "R", "S")]
    for i in labels:
        lig = [xyz[b.GetIdx()] for b in mol.GetAtomWithIdx(i).GetNeighbors()]
        assert len(lig) == 4
        full = det(*lig)
        assert all(
            full * det(*(lig[:j] + [xyz[i]] + lig[j + 1 :])) > 0 for j in range(4)
        )
    mirrored = Chem.Mol(measured)
    for i, (x, y, z) in enumerate(xyz):
        mirrored.GetConformer().SetAtomPosition(i, (-x / 10000, y / 10000, z / 10000))
    Chem.RemoveStereochemistry(mirrored)
    Chem.AssignStereochemistryFrom3D(mirrored, replaceExistingTags=True)
    assert codes(mirrored) == {i: {"R": "S", "S": "R"}[s] for i, s in labels.items()}
    order = list(reversed(range(n)))
    permuted = Chem.RenumberAtoms(measured, order)
    assert {order[j]: v for j, v in codes(permuted).items()} == labels
    root = mapping[0, 5]
    alt = Chem.Mol(measured)
    alt.GetAtomWithIdx(root).InvertChirality()
    flip = codes(alt)
    changed = [i for i in labels if labels[i] != flip[i]]
    assert changed == [root]
    key = Chem.MolToInchiKey(heavy)
    if size == 7:
        assert key == "BNABBHGYYMZMOA-AHIHXIOASA-N"
    return {
        "record": filename,
        "residues": size,
        "atoms": n,
        "heavy": heavy.GetNumAtoms(),
        "formula": rdMolDescriptors.CalcMolFormula(heavy),
        "core": len(core(edges, n)),
        "stereocentres": len(labels),
        "CIP": dict(Counter(labels.values())),
        "clear_ring_disks": len(rings),
        "disjoint_hull_pairs": size * (size - 1) // 2,
        "inchi_key": key,
        "linkages": dict(Counter(str(x[1]) for x in meta["links"])),
    }


if __name__ == "__main__":
    for stem in ("reference-7", "linear-12", "branched-12"):
        for alt in (False,) if stem == "reference-7" else (False, True):
            print(json.dumps(check(stem, alt)), flush=True)
