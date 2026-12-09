"""Verify orientation-sensitive single-ring names and isotope orbit counts."""

from pathlib import Path
from random import Random
import sys
from math import comb
from rdkit import Chem
import regina

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from single_ring_name import name, sdf_record, diagram, constitution
from oriented_knot_name import (
    equivalent,
    enumerated_name,
    named_examples,
    candidates,
    Inconclusive,
    neighbours,
    signature,
)
from knot_meridian_colourings import count_meridian_colourings

D = ROOT / "docs/papers/data/single-ring-names"


def permute(r, order):
    index = {old: new for new, old in enumerate(order)}
    return dict(
        vertex=[r["vertex"][i] for i in order],
        xyz=[r["xyz"][i] for i in order],
        bonds=[(index[j], index[i], b) for i, j, b in reversed(r["bonds"])],
        relations=[(s, [index[i] for i in row]) for s, row in r.get("relations", [])],
    )


def controls():
    for n in (0, 1, 2, 3):
        assert sum(1 for _ in candidates(n)) == [1, 4, 48, 960][n]
    right = regina.ExampleLink.trefoilRight()
    left = regina.ExampleLink.trefoilLeft()
    pure = regina.ExampleLink.unknot()
    assert not equivalent(left, right)
    assert all(
        equivalent(k, regina.Link.fromSig(signature(k))) for _, k in named_examples()
    )
    for move in neighbours(pure):
        assert equivalent(move, pure)
    for k in (left, right):
        u = regina.Link(k)
        u.reverse()
        assert equivalent(u, k)
        mirror = regina.Link(k)
        mirror.reflect()
        assert not equivalent(mirror, k)
    assert enumerated_name(left) != enumerated_name(right)
    try:
        enumerated_name(right, max_candidates=1)
    except Inconclusive:
        pass
    else:
        raise AssertionError("budget must not be a negative decision")

    # A donor and acceptor are ordered even when the incidence edge is undirected.
    def dative_triangle(donor, acceptor):
        m = Chem.RWMol()
        for z in (7, 29, 6):
            a = Chem.Atom(z)
            a.SetNoImplicit(True)
            m.AddAtom(a)
        m.AddBond(donor, acceptor, Chem.BondType.DATIVE)
        for i in (0, 1):
            m.AddBond(i, 2, Chem.BondType.SINGLE)
        m.UpdatePropertyCache(strict=False)
        conf = Chem.Conformer(3)
        for i, xyz in enumerate(((0, 0, 0), (1, 0, 0), (0, 1, 0))):
            conf.SetAtomPosition(i, xyz)
        m.AddConformer(conf)
        return sdf_record(m)

    assert name(dative_triangle(0, 1)) != name(dative_triangle(1, 0))
    # A pendant path may wrap across the view of the cycle. It adds no knot data.
    r = dict(
        vertex=["C"] * 6 + ["O"],
        xyz=[
            (0, 0, 0),
            (6, 0, 0),
            (6, 6, 0),
            (0, 6, 0),
            (1, 1, 3),
            (8, 4, 3),
            (3, 4, -2),
        ],
        bonds=[
            (0, 1, "1"),
            (1, 2, "1"),
            (2, 3, "1"),
            (3, 0, "1"),
            (0, 4, "1"),
            (4, 5, "1"),
            (5, 6, "1"),
        ],
        relations=[("ordered reference", [0, 1, 3])],
    )
    assert name(r) == name(permute(r, [6, 4, 2, 1, 5, 0, 3]))
    other = {**r, "xyz": r["xyz"][:4] + [(-3, 1, 1), (-5, 2, 0), (-8, 3, -1)]}
    assert name(r) == name(other) and name(r)["oriented_knot"] == "unknot"
    diff = {**r, "relations": [("ordered reference", [0, 1, 2])]}
    assert name(r) != name(diff)
    bad = {**r, "xyz": r["xyz"][:4] + [(3, 3, 2), (3, 3, -2), (3, -3, 2)]}
    try:
        name(bad)
    except ValueError:
        pass
    else:
        raise AssertionError("intersecting pendant edge accepted")
    # A specified bond assignment and an unassigned one are distinct scalar colours.
    assert name({**r, "bonds": [(0, 1, "2:E")] + r["bonds"][1:]}) != name(r)


def isotope_check():
    outputs = []
    for mode in ("forward", "reverse"):
        m = Chem.SDMolSupplier(str(D / (mode + "-817.sdf")), removeHs=False)[0]
        rec = sdf_record(m)
        key = name(rec)
        outputs.append((m, rec, key))
        order = list(range(40))
        Random(919).shuffle(order)
        assert key == name(permute(rec, order))
        assert key == name(sdf_record(Chem.RenumberAtoms(m, order)))
        assert key == name(
            {**rec, "xyz": [(z + 121, x - 15, y + 192) for x, y, z in rec["xyz"]]}
        )
        for a in m.GetAtoms():
            assert not a.HasProp("_CIPCode")
    (m, r, key), (m2, r2, key2) = outputs
    assert name({**r, "xyz": [(-x, y, z) for x, y, z in r["xyz"]]}) == key2
    assert name({**r2, "xyz": [(-x, y, z) for x, y, z in r2["xyz"]]}) == key
    assert key["rooted_incidence"] == key2["rooted_incidence"] and {
        key["oriented_knot"],
        key2["oriented_knot"],
    } == {"8_17/atlas", "8_17/reverse"}
    assert (
        Chem.MolToInchi(m) == Chem.MolToInchi(m2)
        and Chem.MolToInchiKey(m) == "AKOZSKYOLYZEAW-NLQHJZJRSA-N"
    )
    assert Chem.MolToSmiles(m) == Chem.MolToSmiles(m2)
    ring = constitution(r["vertex"], r["bonds"])
    events = diagram(r["xyz"], ring)
    assert sorted(
        [count_meridian_colourings(events), count_meridian_colourings(events[::-1])]
    ) == [1, 23]
    # Forget marks, or keep any symmetric one- or two-mark pattern: no orientation is retained.
    for marks in ((), (0,), (0, 1), (1, 7), (1, 4, 7)):
        a = Chem.Mol(m)
        b = Chem.Mol(m)
        for z in (a, b):
            for atom in z.GetAtoms():
                atom.SetIsotope(0)
        for i in marks:
            a.GetAtomWithIdx(i).SetIsotope(13)
            b.GetAtomWithIdx(-i % 40).SetIsotope(13)
        assert name(sdf_record(a)) == name(sdf_record(b))
    print(
        "Same Standard InChI; distinct single-ring names:",
        key["oriented_knot"],
        key2["oriented_knot"],
    )


def isotope_orbits(n):
    neck = set()
    brace = set()
    for delta in ((a, b, n - a - b) for a in range(1, n - 1) for b in range(1, n - a)):
        rot = lambda d: min(d, d[1:] + d[:1], d[2:] + d[:2])
        k = rot(delta)
        neck.add(k)
        brace.add(min(k, rot(delta[::-1])))
    n_orbits = (comb(n, 3) + (2 * n // 3 if n % 3 == 0 else 0)) // n
    # For either parity the sum of three-element subsets fixed by reflections
    # is n*floor((n-1)/2) for odd n, or n*(n-2)/2 for even n.
    assert n_orbits == len(neck)
    assert 2 * len(brace) == n_orbits + (n - 1) // 2
    return len(neck), len(brace)


if __name__ == "__main__":
    controls()
    isotope_check()
    for i in range(3, 26):
        isotope_orbits(i)
    assert isotope_orbits(40) == (247, 133) and isotope_orbits(212) == (7385, 3745)
    print(
        "3 equal markers on C212: 7,385 rotations versus 3,745 rotation/reversal classes."
    )
