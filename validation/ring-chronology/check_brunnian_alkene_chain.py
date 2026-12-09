"""Replay the coordinate, covalent-graph, alkene-frame, and Brunnian checks for spatial chains."""

import random
import sys
from collections import Counter
from functools import partial
from itertools import combinations
from math import acos, degrees, sqrt
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import cross, dot, sub
from brunnian_alkene_chain import (
    bare_read,
    chemical_frames,
    draw,
    extract,
    molecule,
    read,
    reduce_straight,
)
from brunnian_braid import artin_identity, brunnian_family, delete_strand, power
from check_whitehead_cleavage_embedding import verify as verify_motion
from ring_link_diagram import closed_braid, exact_diagram


def normalize(words):
    keys = {}
    return tuple(
        tuple((keys.setdefault(k, len(keys)), o, s) for k, o, s in row) for row in words
    )


def reflected(m):
    out = Chem.Mol(m)
    c = out.GetConformer()
    for i, (x, y, z) in enumerate(c.GetPositions()):
        c.SetAtomPosition(i, (x, y, -z))
    return out


def identifiers(m, n):
    mol = Chem.Mol(m)
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    stereo = Counter(
        (b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None)
        for b in mol.GetBonds()
        if b.GetBondType() == Chem.BondType.DOUBLE
    )
    assert stereo[None] == 2 and stereo["E"] == n - 3 and sum(stereo.values()) == n - 1
    assert all(not a.GetIsotope() for a in mol.GetAtoms())
    inchi = Chem.MolToInchi(mol)
    assert inchi.startswith("InChI=1S/")
    return Chem.MolToSmiles(mol), inchi


def check(n, cap, k):
    paths, bridges = draw(n, cap, k)
    m = molecule(n, cap, k)
    size = len(paths[0])
    assert size == cap * len(brunnian_family(n)) + 12
    assert len(bridges) == n - 1 and m.GetNumAtoms() == n * size
    assert (
        rdMolDescriptors.CalcMolFormula(m)
        == f"C{n * size}H{2 * n * size - 4 * (n - 1)}"
    )
    xyz, cycles, bs = extract(m)
    frames = chemical_frames(xyz, cycles, bs)
    sparse = tuple(reduce_straight(xyz, row) for row in frames)
    words = exact_diagram(xyz, sparse, (1, 3, 10**7))
    braid = power(brunnian_family(n), k)
    assert normalize(words) == normalize(closed_braid(n, braid))
    assert all(artin_identity(n - 1, delete_strand(n, braid, i + 1)) for i in range(n))
    assert read(m) == read(m, other_end=True) == k
    mirror = reflected(m)
    assert read(mirror) == k * (-1) ** (n - 1)
    ids = identifiers(m, n)
    replay = Chem.MolFromMolBlock(Chem.MolToMolBlock(m))
    rdCIPLabeler.AssignCIPLabels(replay)
    assert (
        sum(
            b.HasProp("_CIPCode") and b.GetProp("_CIPCode") == "E"
            for b in replay.GetBonds()
        )
        == n - 3
    )
    assert Chem.MolToInchi(replay) == ids[1]
    assert identifiers(mirror, n) == ids
    order = list(range(m.GetNumAtoms()))
    random.Random(19 + abs(k)).shuffle(order)
    ren = Chem.RenumberAtoms(m, order)
    assert read(ren) == k and identifiers(ren, n) == ids
    return ids


def rejects(text, callback):
    try:
        callback()
    except ValueError as e:
        assert text in str(e), (text, e)
    else:
        raise AssertionError(f"failed to reject {text}")


def invalid():
    xyz, rows, bs = extract(molecule(4, 1, 1))
    # Project a terminal carrier orthogonal to both remote carriers.
    a, b = bs[0]
    left = next(c for c in rows if a in c)
    i = left[(left.index(a) + 1) % len(left)]
    changed = xyz.copy()
    changed[i] = (xyz[i][0], xyz[a][1], xyz[a][2] + 2_000_000)
    rejects("undefined alkene matching", lambda: chemical_frames(changed, rows, bs))
    middle = next(c for c in rows if b in c)
    opposite = middle[(middle.index(b) + len(middle) // 2) % len(middle)]
    altered = (bs[0], (opposite, bs[1][1]), bs[2])
    rejects("antipodal", lambda: chemical_frames(xyz, rows, altered))
    rejects("non-path", lambda: chemical_frames(xyz, rows, (bs[0], bs[0], bs[2])))
    rejects("require", lambda: draw(4, 1, 2))
    t = molecule(4, 1, 1)
    t.GetAtomWithIdx(0).SetIsotope(13)
    rejects("unlabelled", lambda: read(t))


def all_e_check():
    ids = set()
    for k in (-1, 0, 1):
        m = molecule(4, 1, k, all_e=True)
        assert rdMolDescriptors.CalcMolFormula(m) == "C156H300"
        xyz, cycles, bridges = extract(m)
        bonds = tuple((b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in m.GetBonds())
        # Move one unbranched carrier to an orthogonal projection. No pair
        # of heavy bonds crosses at any real time during the interpolation.
        a, _ = bridges[0]
        moved = xyz.copy()
        i = a + 1
        moved[i] = (xyz[i][0], xyz[a][1], xyz[a][2] + 2_000_000)
        assert verify_motion(xyz, moved, bonds) == 12561
        rejects(
            "undefined alkene matching",
            partial(chemical_frames, moved, cycles, bridges),
        )
        assert bare_read(moved, bonds) == bare_read(moved, bonds, other_end=True) == k
        assert all(
            a.GetTotalValence() == 4 and a.GetIsotope() == 0 for a in m.GetAtoms()
        )
        centers = [a for a in m.GetAtoms() if a.GetDegree() == 4]
        assert len(centers) == 2

        def angle(u, v):
            return degrees(acos(dot(u, v) / sqrt(dot(u, u) * dot(v, v))))

        for a in centers:
            v = a.GetIdx()
            nbrs = [b.GetIdx() for b in a.GetNeighbors()]
            assert sum(m.GetAtomWithIdx(i).GetTotalNumHs() == 3 for i in nbrs) == 2
            rays = [sub(xyz[i], xyz[v]) for i in nbrs]
            assert all(108 < angle(u, w) < 111 for u, w in combinations(rays, 2))
            # Each triangular face separates its opposite ligand from the
            # exterior, with the center strictly on the opposite ligand's side.
            for i in range(4):
                face = [xyz[j] for t, j in enumerate(nbrs) if t != i]
                normal = cross(sub(face[1], face[0]), sub(face[2], face[0]))
                assert (
                    dot(normal, sub(xyz[v], face[0]))
                    * dot(normal, sub(xyz[nbrs[i]], face[0]))
                    > 0
                )
        for a, b in bridges:
            group = {a, b}
            for hub in (a, b):
                nbrs = [i.GetIdx() for i in m.GetAtomWithIdx(hub).GetNeighbors()]
                group.update(nbrs)
                rays = [sub(xyz[i], xyz[hub]) for i in nbrs]
                assert all(116 < angle(u, w) < 127 for u, w in combinations(rays, 2))
            arm = next(i for i in group if i not in (a, b))
            normal = cross(sub(xyz[b], xyz[a]), sub(xyz[arm], xyz[a]))
            assert any(normal) and all(
                not dot(normal, sub(xyz[i], xyz[a])) for i in group
            )
        for other, sign in ((m, k), (reflected(m), -k)):
            assert read(other) == read(other, other_end=True) == sign
            order = list(range(other.GetNumAtoms()))
            random.Random(269).shuffle(order)
            for model in (other, Chem.RenumberAtoms(other, order)):
                assert read(model) == sign
                points = [
                    tuple(round(float(v) * 1_000_000) for v in pt)
                    for pt in model.GetConformer().GetPositions()
                ]
                unlabeled = tuple(
                    (b.GetBeginAtomIdx(), b.GetEndAtomIdx()) for b in model.GetBonds()
                )
                assert (
                    bare_read(points, unlabeled)
                    == bare_read(points, unlabeled, other_end=True)
                    == sign
                )
                Chem.RemoveStereochemistry(model)
                Chem.AssignStereochemistryFrom3D(model)
                rdCIPLabeler.AssignCIPLabels(model)
                assert [
                    b.GetProp("_CIPCode")
                    for b in model.GetBonds()
                    if b.GetBondType() == Chem.BondType.DOUBLE
                ] == ["E"] * 3
                assert not any(a.HasProp("_CIPCode") for a in model.GetAtoms())
                ids.add((Chem.MolToSmiles(model), Chem.MolToInchi(model)))
                replay = Chem.MolFromMolBlock(Chem.MolToMolBlock(model))
                assert Chem.MolToInchi(replay) == Chem.MolToInchi(model)
    assert len(ids) == 1
    ((_, inchi),) = ids
    assert Chem.InchiToInchiKey(inchi) == "JFYHACFGFUOJTN-PRCITQRGSA-N"
    deposit = (
        ROOT / "docs/papers/data/brunnian-alkene-chain/schematic-four-ring-all-E.sdf"
    )
    (record,) = Chem.SDMolSupplier(str(deposit))
    assert read(record) == 1 and Chem.MolToInchi(record) == inchi
    print(
        "C156H300: all three alkenes E, no tetrahedral descriptors, one identifier pair, chemical signs -1, 0 and +1.",
        flush=True,
    )


def main():
    invalid()
    all_e_check()
    for n, cap in ((3, 1), (4, 1), (4, 2), (5, 1)):
        ids = {check(n, cap, k) for k in range(-cap, cap + 1)}
        assert len(ids) == 1
        ((_smi, inchi),) = ids
        print(
            f"{n} rings, capacity {cap}, {len(draw(n, cap, 0)[0][0])} carbons/ring: {-cap} through {cap}; {Chem.InchiToInchiKey(inchi)}.",
            flush=True,
        )
    # A higher-order geometric mirror check; avoid unnecessary InChI size limits.
    m = molecule(6, 1, 1)
    assert read(m) == read(m, other_end=True) == 1 and read(reflected(m)) == -1
    print(
        "Six-ring order and mirror signs passed. Missing matchings and antipodal frames rejected."
    )


if __name__ == "__main__":
    main()
