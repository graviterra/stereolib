"""Exact paths exchanging the two ends in all six reversal pairs of the saturated unlink.

The explicit interpolations use every heavy bond and all four stereochemical
C–H bonds. No local chirality sign or carbon-centered tetrahedron degenerates.
The destination is a proper rotation of the end-exchanged deposited record.
"""

import gzip
import sys
from itertools import combinations
from pathlib import Path

from rdkit import Chem

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_mirror_path import separate_incident, separate_nonincident
from check_diether_stereo_orbits import HUBS, LETTERS, PACKET, constitutional, edges
from check_linked_diol_stereo import certify_junction

# Rounded unit quaternions discovered numerically. Exact integer products in
# the verifier give rational SO(3) matrices, without rounding either endpoint.
QUATERNIONS = {
    "RRRS": (526, 98129, 19226, 920),
    "RRSR": (41453, 45732, 50713, -60153),
    "RRSS": (63, -81104, -22016, 54198),
    "RSRS": (53869, -64543, -39615, 36919),
    "RSSS": (7113, -37149, -13170, 91629),
    "SRSS": (5187, 88631, 22912, 39910),
}


def rotation(q):
    w, x, y, z = q
    d = sum(i * i for i in q)
    mat = (
        (d - 2 * y * y - 2 * z * z, 2 * (x * y - w * z), 2 * (x * z + w * y)),
        (2 * (x * y + w * z), d - 2 * x * x - 2 * z * z, 2 * (y * z - w * x)),
        (2 * (x * z - w * y), 2 * (y * z + w * x), d - 2 * x * x - 2 * y * y),
    )
    for i in range(3):
        for j in range(3):
            assert sum(a * b for a, b in zip(mat[i], mat[j], strict=True)) == (
                d * d if i == j else 0
            )
    a, b, c = mat
    assert (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
        == d**3
    )
    return d, mat


def certificate(a, b, test, depth=0):
    if test(a, b):
        return 1
    if depth >= 16:
        raise ValueError("no interval certificate for this path")
    midpoint = [
        [x + y for x, y in zip(i, j, strict=True)] for i, j in zip(a, b, strict=True)
    ]
    return certificate(
        [[2 * x for x in row] for row in a], midpoint, test, depth + 1
    ) + certificate(midpoint, [[2 * x for x in row] for row in b], test, depth + 1)


def good_center(a, b):
    try:
        certify_junction(a, b, 0, (1, 2, 3, 4))
    except AssertionError:
        return False
    return True


def grid(m, ids):
    pos = m.GetConformer().GetPositions()
    return [tuple(round(float(v) * 1_000_000) for v in pos[i]) for i in ids]


def check(m, n, q):
    g, t = map(constitutional, (m, n))
    matches = t.GetSubstructMatches(g, uniquify=False, useChirality=False)
    (perm,) = (p for p in matches if tuple(p[i] for i in HUBS) == HUBS[::-1])
    # Heavy vertices are followed by the four protium atoms of the stereocentres.
    origin = list(range(72))
    target = list(perm)
    for a, b in zip(HUBS, HUBS[::-1], strict=True):
        for mol, ids, i in ((m, origin, a), (n, target, b)):
            (h,) = (
                j.GetIdx()
                for j in mol.GetAtomWithIdx(i).GetNeighbors()
                if j.GetAtomicNum() == 1
            )
            ids.append(h)
    d, mat = rotation(q)
    a = [[d * x for x in v] for v in grid(m, origin)]
    b = [
        [
            sum(x * y for x, y in zip(pt, col, strict=True))
            for col in zip(*mat, strict=True)
        ]
        for pt in grid(n, target)
    ]
    bonds = [
        tuple(origin.index(i) for i in pair)
        for pair in edges(m)
        if all(i in origin for i in pair)
    ]
    assert {tuple(sorted((target[i], target[j]))) for i, j in bonds} == {
        p for p in edges(n) if all(i in target for i in p)
    }
    cert = 0
    for e, f in combinations(bonds, 2):
        common = set(e) & set(f)
        if common:
            (h,) = common
            ids = (h, next(i for i in e if i != h), next(i for i in f if i != h))
            test = separate_incident
        else:
            ids = e + f
            test = separate_nonincident
        cert += certificate([a[j] for j in ids], [b[j] for j in ids], test)
    for i in HUBS:
        ids = (
            i,
            *(origin.index(j.GetIdx()) for j in m.GetAtomWithIdx(i).GetNeighbors()),
        )
        cert += certificate([a[j] for j in ids], [b[j] for j in ids], good_center)
    assert len(bonds) == 78
    return cert


def main():
    with gzip.open(PACKET, "rb") as f:
        records = {
            m.GetProp("OrderedCIP"): m
            for m in Chem.ForwardSDMolSupplier(f, removeHs=False)
            if m.GetProp("ParentState") == "unlink"
        }
    assert set(records) == LETTERS and set(QUATERNIONS) == {
        s for s in LETTERS if s < s[::-1]
    }
    for s, q in QUATERNIONS.items():
        count = check(records[s], records[s[::-1]], q)
        print(
            f"Unlink {s} <-> {s[::-1]}: 3,003 bond pairs and four centers over the whole motion ({count} terminal interval certificates)."
        )
    print(
        "16 unlink witnesses occupy exactly 10 classes with tetrahedral configurations retained."
    )


if __name__ == "__main__":
    main()
