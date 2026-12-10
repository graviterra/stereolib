"""Full-atom three-pole K3,4 model with no isotope labels and an unrecorded trefoil hand."""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations, permutations
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from check_three_pole_trefoils import hexagons
from short_ring_motion_name import hexagon_class
from six_vertex_subgraph_profile import profile

DATA = ROOT / "docs/papers/data/three-pole"
EDGES = [(i, j) for i in (0, 1, 2) for j in (3, 4, 5, 6)] + [
    (i, i + 4) for i in (3, 4, 5, 6)
]
BASE = ((0, 0, 0), (60, 0, 0), (0, 60, 0))
INCHI = "InChI=1S/C7H4/c1-5-2-6(1)3(5)7(1,2)4(5)6/h1-4H/t1-,2-,3-,4-,5?,6?,7?"


def chemical_record(record):
    rw = Chem.RWMol()
    for symbol in record["vertex"]:
        rw.AddAtom(Chem.Atom(symbol))
    for a, b, order in record["bonds"]:
        assert order == "single"
        rw.AddBond(a, b, Chem.BondType.SINGLE)
    m = rw.GetMol()
    Chem.SanitizeMol(m)
    conf = Chem.Conformer(11)
    conf.Set3D(True)
    for i, point in enumerate(record["xyz"]):
        conf.SetAtomPosition(i, tuple(v / 10 for v in point))
    m.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    assert not any(a.HasProp("_CIPCode") for a in m.GetAtoms())
    return Chem.MolToSmiles(m), Chem.MolToInchi(m)


def local_profile(xyz):
    ranks = []
    for j in range(3, 7):
        x, y, z = xyz[j]
        ranks.append(tuple(Q(v, abs(z)) for v in (60 - x - y, x, y)))
        # Center lies at (5/6) H + (1/18)(U0+U1+U2).
        assert z and all(
            18 * xyz[j][i] == 15 * xyz[j + 4][i] + sum(u[i] for u in BASE)
            for i in range(3)
        )
    voters = tuple(tuple(sorted(range(4), key=lambda i: ranks[i][j])) for j in range(3))
    majority = {
        (i, j)
        for i, j in permutations(range(4), 2)
        if sum(v.index(i) < v.index(j) for v in voters) >= 2
    }
    return voters, majority


def main():
    records = [
        json.loads((DATA / (n + ".json")).read_text())
        for n in ("cycle-positive", "cycle-swapped", "cycle-mirror")
    ]
    # A fixed proper rotation and one allowed base exchange match the swapped
    # record to the literal mirror, with hydrogens and all CH sites carried along.
    xyz = [r["xyz"] for r in records]
    assert xyz[2] == [[x, y, -z] for x, y, z in xyz[0]]
    rotated = [[y, x, -z] for x, y, z in xyz[2]]
    rotated[1], rotated[2] = rotated[2], rotated[1]
    assert rotated == xyz[1]
    assert all(tuple(map(tuple, p[:3])) == BASE for p in xyz)
    assert all(
        r["vertex"] == ["C"] * 7 + ["H"] * 4
        and r["tetrahedral_centers"] == [3, 4, 5, 6]
        for r in records
    )
    assert all([tuple(e[:2]) for e in r["bonds"]] == EDGES for r in records)
    identifiers = {chemical_record(r) for r in records}
    assert len(identifiers) == 1 and next(iter(identifiers))[1] == INCHI
    observations = []
    for p in xyz:
        embedded(p, EDGES)
        observations.append(local_profile(p))
    assert observations[0][1] == observations[1][1] == observations[2][1]
    assert observations[0][0] == (
        observations[1][0][0],
        observations[1][0][2],
        observations[1][0][1],
    )
    for sample, p in enumerate(xyz):
        knots = [
            (c, h)
            for c in hexagons(range(3, 7))
            if (h := hexagon_class(tuple(p[i] for i in c)))[0] != "unknot"
        ]
        hand = "right-trefoil" if sample == 0 else "left-trefoil"
        assert len(knots) == 1 and knots[0][1][0] == hand
        assert set(knots[0][0]) == set(range(6))
        # Each of the four K3,3 occurrences supplies a classical Simon reading.
        signs = []
        for triple in combinations(range(3, 7), 3):
            q = [p[i] for i in (0, 1, 2, *triple)]
            k33 = [(a, b) for a in range(3) for b in range(3, 6)]
            signs.extend(
                val for kind, _, val in profile(q, k33)["readings"] if kind == "simon"
            )
        assert signs == ([3, 1, -1, 1] if sample != 2 else [-3, -1, 1, -1])
        print(
            f"Drawing {sample + 1}: unique knotted hexagon {knots[0]}, signed K3,3 readings {signs}."
        )
    print(
        "RDKit",
        rdBase.rdkitVersion,
        "same isomeric SMILES and full Standard InChI in all three records; no atom CIP labels.",
    )
    print(INCHI)


if __name__ == "__main__":
    main()
