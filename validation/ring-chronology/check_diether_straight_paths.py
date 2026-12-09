"""Replay straight-bond exchanges between linked stereoisomers of the saturated diether.

The deposited integer waypoints are the certificate input. No trajectory search or
floating-point stereochemical evaluation is used in the closed-interval tests.
"""
import gzip
from itertools import combinations, product
from pathlib import Path

import numpy as np
from rdkit import Chem

from alkene_link_mirror_path import separate_incident, separate_nonincident
from check_diether_end_exchange import certificate, good_center, grid
from check_diether_stereo_orbits import HUBS, PACKET, constitutional, edges

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/diether-straight-paths"


def image(code, tag):
    other = code[::-1]
    return other.translate(str.maketrans("RS", "SR")) if tag == "positive" else other


def atom_order(mol, heavy):
    order = list(heavy)
    for i in HUBS:
        h, = (n.GetIdx() for n in mol.GetAtomWithIdx(heavy[i]).GetNeighbors()
              if n.GetAtomicNum() == 1)
        order.append(h)
    return order


def replay(source, target, tag, path):
    g, h = map(constitutional, (source, target))
    matches = h.GetSubstructMatches(g, uniquify=False, useChirality=False)
    perm, = (p for p in matches if tuple(p[i] for i in HUBS) == HUBS[::-1])
    assert len(matches) == 2
    s = atom_order(source, range(72))
    t = atom_order(target, perm)
    with np.load(path, allow_pickle=False) as data:
        assert data.files == ["path"]
        raw = data["path"]
    assert raw.dtype == np.int64 and raw.ndim == 3 and raw.shape[1:] == (76, 3)
    assert len(raw) >= 2
    # Promote to unbounded Python integers before all determinant products.
    frames = raw.tolist()
    start = grid(source, s)
    stop = grid(target, t)
    assert frames[0] == [list(p) for p in start]
    assert frames[-1] == [[-x if tag == "positive" else x, y, z] for x, y, z in stop]
    bonds = {tuple(sorted((s.index(i), s.index(j))))
             for i, j in edges(source) if i in s and j in s}
    assert bonds == {tuple(sorted((t.index(i), t.index(j))))
                     for i, j in edges(target) if i in t and j in t}
    assert len(bonds) == 78
    checks = []
    for e, f in combinations(sorted(bonds), 2):
        shared = set(e) & set(f)
        if shared:
            v, = shared
            ids = (v, next(i for i in e if i != v), next(i for i in f if i != v))
            checks.append((ids, separate_incident))
        else:
            checks.append((e + f, separate_nonincident))
    for i in HUBS:
        ns = tuple(s.index(a.GetIdx()) for a in source.GetAtomWithIdx(i).GetNeighbors())
        assert len(ns) == 4
        checks.append(((i, *ns), good_center))
    assert len(checks) == 3007
    leaves = 0
    for a, b in zip(frames, frames[1:]):
        for ids, test in checks:
            leaves += certificate([a[i] for i in ids], [b[i] for i in ids], test)
    return len(frames) - 1, leaves


def main():
    words = ["".join(x) for x in product("RS", repeat=4)]
    total_segments = total_leaves = 0
    with gzip.open(PACKET, "rb") as fh:
        records = {(m.GetProp("ParentState"), m.GetProp("OrderedCIP")): m
                   for m in Chem.ForwardSDMolSupplier(fh, removeHs=False)}
    for tag in ("negative", "positive"):
        checked = set()
        expected = {w for w in words if w < image(w, tag) or (tag == "positive" and w == image(w, tag))}
        assert len(expected) == (6 if tag == "negative" else 10)
        for path in sorted((DATA / tag).glob("*.npz")):
            code = path.stem
            assert code in expected
            target = image(code, tag)
            segments, leaves = replay(records[tag, code], records[tag, target], tag, path)
            checked.add(code)
            total_segments += segments
            total_leaves += leaves
            print(tag, code, target, segments, leaves)
        assert checked == expected
    print(f"Verified all 16 paths, {total_segments} straight interpolations, "
          f"{total_leaves:,} interval certificates.")


if __name__ == "__main__":
    main()
