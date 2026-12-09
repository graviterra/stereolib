"""Six components of ordered K2,3 with two strict bridgeheads and isotope controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from marked_bicyclopentane import affine_coordinates, component, name
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

DATA = ROOT / "docs/papers/data/marked-bicyclopentane"
EDGES = [(i, j) for i in (0, 1) for j in (2, 3, 4)]


def realization(bs):
    # A at unit height. U_1, U_2, U_3 are (0,0), (1,0), (0,1).
    return [(0, 0, 1), (bs[1], bs[2], 1 - sum(bs)), (0, 0, 0), (1, 0, 0), (0, 1, 0)]


def polygon_check():
    counts = Counter()
    for triple in product(range(-4, 5), repeat=3):
        bs = tuple(Q(x, 3) for x in triple)
        points = realization(bs)
        sign, (h, *read) = affine_coordinates(points)
        assert sign == -1 and list(bs) == read
        if not h:
            continue
        try:
            embedded(points, EDGES)
        except ValueError:
            try:
                component(points)
            except ValueError:
                counts["rejected"] += 1
                continue
            raise AssertionError(("accepted self-contact", bs))
        sig = component(points)
        counts[sig] += 1
        delta = sig[-1]
        target = (Q(delta, 6) if delta else Q(2, 3),) * 3
        # Finite checks along the proof's straightening segment.
        for t in (Q(1, 3), Q(2, 3), Q(1)):
            intermediate = realization(
                tuple((1 - t) * v + t * w for v, w in zip(bs, target))
            )
            embedded(intermediate, EDGES)
            assert component(intermediate) == sig
        reverse = [points[1], points[0], *points[2:]]
        assert component(reverse) == (sig[1], sig[0], -delta)
        assert component([(-x, y, z) for x, y, z in points]) == (
            -sig[0],
            -sig[1],
            delta,
        )
    assert len(counts) == 4 and min(counts.values()) > 0
    return counts


def release_one_hub():
    positive, negative = (Q(1, 6),) * 3, (Q(-1, 6),) * 3
    exits = [
        (positive, (Q(2, 3),) * 3, (Q(1, 3),) * 3),
        (negative, (Q(2), Q(-1, 6), Q(-1, 6)), (Q(4, 3), Q(-1, 6), Q(-1, 6))),
    ]
    for start, end, planar in exits:
        assert sum(planar) == 1 and all(planar)
        embedded(realization(planar), EDGES)
        for t in (Q(j, 24) for j in range(25)):
            bs = tuple((1 - t) * x + t * y for x, y in zip(start, end))
            embedded(realization(bs), EDGES)
        assert 1 - sum(end) < 0


def ordinary(record):
    mol = Chem.RWMol()
    for v in record["vertex"]:
        atom = Chem.Atom("C" if v == "13C" else v)
        if v == "13C":
            atom.SetIsotope(13)
        mol.AddAtom(atom)
    for i, j, _ in record["bonds"]:
        mol.AddBond(i, j, Chem.BondType.SINGLE)
    mol = mol.GetMol()
    conf = Chem.Conformer(mol.GetNumAtoms())
    conf.Set3D(True)
    for i, p in enumerate(record["xyz"]):
        conf.SetAtomPosition(i, tuple(v / 20 for v in p))
    mol.AddConformer(conf)
    Chem.SanitizeMol(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    assert not any(atom.HasProp("_CIPCode") for atom in mol.GetAtoms())
    return Chem.MolToInchi(mol), Chem.MolToInchiKey(mol)


def reindex(r, order):
    idx = {v: i for i, v in enumerate(order)}
    return dict(
        vertex=[r["vertex"][i] for i in order],
        xyz=[r["xyz"][i] for i in order],
        bonds=[(idx[i], idx[j], b) for i, j, b in r["bonds"]],
        tetrahedral_centers=[idx[h] for h in r["tetrahedral_centers"]],
    )


def main():
    counts = polygon_check()
    release_one_hub()
    records = [
        json.loads((DATA / (p + ".json")).read_text())
        for p in ("labelled-outer", "labelled-inner", "opposite-sides")
    ]
    k = list(map(name, records))
    assert len({json.dumps(n) for n in k}) == 3
    unmarked = [name(dict(r, vertex=["C"] * 5 + ["H"] * 8)) for r in records]
    assert unmarked[0] == unmarked[1] and unmarked[0] != unmarked[2]
    full = set()
    for r, key in zip(records, k):
        assert name(reindex(r, [1, 5, 4, 3, 8, 2, 0, 7, 12, 10, 9, 6, 11])) == key
        reflected = dict(r, xyz=[[-x, y, z] for x, y, z in r["xyz"]])
        assert name(reflected) == key
        # Remove every core automorphism by distinguishing hubs and bridges.
        for sample in (r, reflected):
            full.add(
                json.dumps(
                    name(
                        dict(
                            sample,
                            vertex=r["vertex"][:2] + ["12C", "13C", "14C"] + ["H"] * 8,
                        )
                    )
                )
            )
    assert len(full) == 6
    inner, outer, opposite = map(ordinary, records)
    assert inner == outer and inner[1] == "MKCBRYIXFFGIKN-CLVNALKDSA-N"
    assert opposite[1] == "MKCBRYIXFFGIKN-HYBOMDEISA-N"
    # Holding only one strict hub is outside this reader's contract.
    try:
        name(dict(records[0], tetrahedral_centers=[0]))
    except ValueError:
        pass
    else:
        raise AssertionError("missing bridgehead accepted")
    inch, key = ordinary(records[0])
    print(
        "Two strict bridgeheads give 6 labelled, 3 single-hub-isotope, and 2 unlabelled classes."
    )
    print("Same-side pair shares Standard InChI and key:", inch, key)
    print("Opposite-side control:", opposite[0], opposite[1])
    print("Lattice comparison against segment embedding predicates:", dict(counts))


if __name__ == "__main__":
    main()
