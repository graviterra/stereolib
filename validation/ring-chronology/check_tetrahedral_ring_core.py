"""Exact endpoint and sign-transfer regressions for the tetrahedral 2-core theorem."""

from itertools import combinations, permutations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from tetrahedral_ring_core import residual_motion, tetrahedral_sign
from check_diether_all_atom_paths import PACKET, HUBS, raw
from rdkit import Chem
import gzip


def local_cases():
    pts = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (-1, -1, -1)]
    lig = [1, 2, 3, 4]
    for perm in permutations(lig):
        odd = sum(a > b for a, b in combinations(perm, 2)) % 2
        assert tetrahedral_sign(pts, 0, perm) == (-1) ** odd
    for q in [(-1, -1, 0), (-1, 1, -1)]:
        try:
            tetrahedral_sign([*pts[:4], q], 0, lig)
        except ValueError:
            pass
        else:
            raise AssertionError("noninterior centre accepted")
    # Start with a tetrahedral hub, then add bonds among its neighbours to
    # place two, three or four rays on cycles. The realizations are subgraphs
    # of a tetrahedron with its interior vertex joined to the corners.
    for d, ties in [(2, [(1, 2)]), (3, [(1, 2), (2, 3)]), (4, [(1, 2), (3, 4)])]:
        edges = [(0, i) for i in lig] + ties
        m = dict(
            vertex=["C"] * 5,
            bonds=[(i, j, "single") for i, j in edges],
            xyz=pts,
            tetrahedral_centers=[0],
        )
        r = residual_motion(m)
        assert len(r["core_vertices"]) == d + 1 and len(r["motion_constraints"]) == (
            d >= 3
        )
        if d >= 3:
            assert r["motion_constraints"] == [dict(center=0, ligands=lig[:d], sign=1)]
        mir = residual_motion({**m, "xyz": [(-x, y, z) for x, y, z in pts]})
        assert mir["endpoint_frames"][0]["sign"] == -1
        assert mir["motion_constraints"] == [
            {**c, "sign": -c["sign"]} for c in r["motion_constraints"]
        ]


def actual_diether():
    n = 0
    with gzip.open(PACKET, "rb") as f:
        for m in Chem.ForwardSDMolSupplier(f, removeHs=False):
            # Coordinates on the original packet's integer grid.
            xyz = raw(m, range(m.GetNumAtoms())).tolist()
            # Use integer operations in the exact embedding test as in the molecular reader.
            rec = dict(
                vertex=[a.GetSymbol() for a in m.GetAtoms()],
                bonds=[
                    (b.GetBeginAtomIdx(), b.GetEndAtomIdx(), "single")
                    for b in m.GetBonds()
                ],
                xyz=xyz,
                tetrahedral_centers=list(HUBS),
            )
            r = residual_motion(rec)
            assert len(r["core_vertices"]) == 72 and len(r["core_edges"]) == 74
            assert [
                (v["center"], len(v["ligands"])) for v in r["motion_constraints"]
            ] == [(h, 3) for h in HUBS]
            for v in r["motion_constraints"]:
                h = v["center"]
                others = [
                    a.GetIdx()
                    for a in m.GetAtomWithIdx(h).GetNeighbors()
                    if a.GetAtomicNum() == 1
                ]
                assert len(others) == 1
                assert tetrahedral_sign(xyz, h, v["ligands"] + others) == v["sign"]
            n += 1
    assert n == 48


if __name__ == "__main__":
    local_cases()
    actual_diether()
    print(
        "All 24 orderings and 2/3/4 retained-ray controls pass. Each of 48 full diethers reduces to 72 atoms and four three-ray signs."
    )
