"""All 16 unlinked 208-atom records match the mirrors of their R/S complements.

Eight exact single-chord paths cover the 16 directed comparisons by reflection
and time reversal. All heavy bonds and four stereogenic C–H bonds remain straight;
every stereocentre stays strictly inside its ligand tetrahedron.
"""

import gzip

from check_diether_diamond_symmetries import verify_path
from check_diether_end_exchange import certificate, good_center, grid, rotation
from check_diether_stereo_orbits import HUBS, LETTERS, PACKET, edges, geometric_codes
from rdkit import Chem

QUATERNIONS = {
    "RRRR": (16417, 1105, 98622, -1712),
    "RRRS": (82269, 219, 55896, -10364),
    "RRSR": (84484, 13, 52467, -10471),
    "RRSS": (51404, -1079, 85219, -9707),
    "RSRR": (49550, 240, 86387, -9053),
    "RSRS": (37779, 49579, 41316, 66390),
    "RSSR": (76561, 492, 63637, -9404),
    "RSSS": (26601, -2260, 96326, -2942),
}


def complement(word):
    return word.translate(str.maketrans("RS", "SR"))


def mirror_frames(m, n, q, ids):
    """Return integer frames with a common global denominator, in the given atom order."""
    d, mat = rotation(q)
    a = [[d * v for v in pt] for pt in grid(m, ids)]
    b = []
    for x, y, z in grid(n, ids):
        reflected = (-x, y, z)
        b.append(
            [
                sum(i * j for i, j in zip(reflected, col, strict=True))
                for col in zip(*mat, strict=True)
            ]
        )
    return a, b


def check(m, n, s):
    assert edges(m) == edges(n)
    assert geometric_codes(m) == dict(zip(HUBS, s, strict=True))
    assert geometric_codes(n) == dict(zip(HUBS, complement(s), strict=True))
    ids = [a.GetIdx() for a in m.GetAtoms() if a.GetAtomicNum() != 1]
    assert ids == list(range(72))
    neighbors = []
    for h in HUBS:
        ns = tuple(a.GetIdx() for a in m.GetAtomWithIdx(h).GetNeighbors())
        (c_h,) = (i for i in ns if m.GetAtomWithIdx(i).GetAtomicNum() == 1)
        ids.append(c_h)
        neighbors.append(ns)
    inds = {j: i for i, j in enumerate(ids)}
    bonds = [(inds[i], inds[j]) for i, j in edges(m) if i in inds and j in inds]
    assert len(bonds) == 78
    a, b = mirror_frames(m, n, QUATERNIONS[s], ids)
    cnt = verify_path(a, b, bonds)
    for h, ligands in zip(HUBS, neighbors, strict=True):
        row = [inds[i] for i in (h, *ligands)]
        cnt += certificate([a[i] for i in row], [b[i] for i in row], good_center)
    return cnt


def main():
    with gzip.open(PACKET, "rb") as f:
        records = {
            m.GetProp("OrderedCIP"): m
            for m in Chem.ForwardSDMolSupplier(f, removeHs=False)
            if m.GetProp("ParentState") == "unlink"
        }
    assert set(records) == LETTERS and set(QUATERNIONS) == {
        s for s in LETTERS if s < complement(s)
    }
    for s in sorted(QUATERNIONS):
        t = complement(s)
        count = check(records[s], records[t], s)
        print(
            f"unlink {s} to mirror of {t}: 3,003 bond pairs and four stereocentres over the entire path ({count} interval certificates)."
        )
    print(
        "All sixteen unlinked records match the mirrors of their ordered R/S complements."
    )


if __name__ == "__main__":
    main()
