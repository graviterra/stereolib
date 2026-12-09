"""Coordinate, graph-renumbering and independent knot tests for the short-ring identifier."""

import json
import sys
from itertools import permutations
from math import gcd
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import cross, embedded, sub
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler
from short_ring_motion_name import (
    hexagon_class,
    name,
    small_knot,
    tetrahedral_relations,
)
from single_ring_name import name as pl_name
from tetrahedral_ring_core import tetrahedral_sign

TREFOIL = ((0, -3, -3), (-2, 1, 1), (-2, 3, -3), (0, -3, 0), (-3, 2, -2), (0, 1, 1))
PLANAR = ((0, 0, 0), (4, 0, 0), (5, 2, 0), (4, 5, 0), (0, 5, 0), (-1, 2, 0))


def record(points, marking="none"):
    n = len(points)
    xyz = [tuple(100 * v for v in p) for p in points]
    vertex = ["C"] * n
    bonds = [(i, (i + 1) % n, "single") for i in range(n)]
    if marking == "atom":
        vertex[0] = "13C"
    elif marking == "isotopes":
        vertex[0] = vertex[1] = "13C"
    elif marking == "spaced":
        vertex[0] = vertex[2] = "13C"
    elif marking == "bond":
        bonds[0] = (0, 1, "distinguished bond")
    elif marking in ("branch", "branches"):
        for h in range(1 if marking == "branch" else 2):
            # A rooted tree with a fork, on a scale much smaller than the ring.
            bases = [(1, 3, 5), (2, 5, 7), (0, 6, 5)]
            root = len(xyz)
            x, y, z = xyz[h]
            xyz.extend((x + a, y + b, z + c) for a, b, c in bases)
            vertex.extend(("C", "C", "O"))
            bonds.extend(
                (
                    (h, root, "single"),
                    (root, root + 1, "single"),
                    (root, root + 2, "single"),
                )
            )
    elif marking != "none":
        raise ValueError(marking)
    return {"vertex": vertex, "bonds": bonds, "xyz": xyz}


def permute(r):
    order = list(range(len(r["xyz"])))
    Random(449).shuffle(order)
    ix = {old: new for new, old in enumerate(order)}
    return {
        "xyz": [r["xyz"][j] for j in order],
        "vertex": [r["vertex"][j] for j in order],
        "bonds": [(ix[b], ix[a], k) for a, b, k in reversed(r["bonds"])],
        "relations": [
            (label, [ix[i] for i in row]) for label, row in r.get("relations", ())
        ],
        "tetrahedral_centers": [ix[h] for h in r.get("tetrahedral_centers", ())],
    }


def check_hexagons():
    p = TREFOIL
    hand, curl = hexagon_class(p)
    assert (hand, curl) == ("left-trefoil", 1) and small_knot(p) == hand
    for a in range(6):
        for d in (1, -1):
            v = tuple(p[(a + j * d) % 6] for j in range(6))
            assert hexagon_class(v) == (hand, curl * d * (-1) ** a)
    variants = [PLANAR, p, p[1:] + p[:1]]
    variants.extend(tuple((-x, y, z) for x, y, z in row) for row in variants[1:])
    for marking, expected in (
        ("none", 3),
        ("atom", 3),
        ("spaced", 3),
        ("branch", 3),
        ("isotopes", 5),
        ("bond", 5),
        ("branches", 5),
    ):
        rows = [record(q, marking) for q in variants]
        names = [name(r) for r in rows]
        assert len({(n["ambient_knot"], n["component"]) for n in names}) == expected
        assert all(n == name(permute(r)) for r, n in zip(rows, names, strict=True))
        assert pl_name(rows[1]) == pl_name(rows[2])
        assert pl_name(rows[3]) == pl_name(rows[4])
        assert names[1]["rooted_incidence"] == names[2]["rooted_incidence"]
        print(f"{marking}: {expected} straight-bond components, three ambient types")

    # Translate, rotate, and scale far past machine integer range.
    r = record(p, "branches")
    moved = {
        **r,
        "xyz": [(3**53 * (z + 17), 3**53 * (x - 4), 3**53 * y) for x, y, z in r["xyz"]],
    }
    assert name(r) == name(moved)
    # Controls in the boundary of general position, including a straight-through atom.
    for v in (
        PLANAR,
        ((0, 0, 0), (1, 0, 0), (2, 0, 0), (2, 1, 1), (0, 2, 0), (-1, 1, 0)),
    ):
        assert hexagon_class(v) == ("unknot", 0) and small_knot(v) == "unknot"
    for n in (3, 4, 5):
        r = record(PLANAR[:n], "branches")
        assert name(r)["component"] == 0 and name(r)["ambient_knot"] == "unknot"
    # Touching nonincident edges or a crossed pendant invalidate the input graph.
    bad = record(p, "branches")
    bad["xyz"][-1] = bad["xyz"][4]
    try:
        name(bad)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a nonembedded graph")


def random_check():
    rng = Random(24901977)
    cycle = [(i, (i + 1) % 6) for i in range(6)]
    counts = {}
    for _ in range(5000):
        p = [tuple(rng.randrange(-6, 7) for _ in range(3)) for _ in range(6)]
        try:
            embedded(p, cycle)
        except ValueError:
            continue
        k, _ = hexagon_class(p)
        assert small_knot(p) == k
        counts[k] = counts.get(k, 0) + 1
    assert set(counts) == {"unknot", "left-trefoil", "right-trefoil"}
    print("Exact Calvo/Jones agreement on random valid six-edge rings:", counts)


def check_heptagons():
    # A figure-eight with four coplanar atoms, from the Xi verifier.
    p = (
        (-12, 0, 6),
        (6, 0, 6),
        (-2, 4, 4),
        (-3, 6, -24),
        (6, -6, 42),
        (0, -6, 0),
        (0, 12, 0),
    )
    assert small_knot(p) == "figure-eight"

    def asymmetric(points):
        r = record(points)
        for i in (0, 1, 3):
            r["vertex"][i] = "13C"
        return r

    left = asymmetric(p)
    right = asymmetric((p[0], *p[:0:-1]))
    a, b = name(left), name(right)
    assert a["ambient_knot"] == b["ambient_knot"] == "figure-eight"
    assert (
        a["component"] == -b["component"] != 0
        and a["rooted_incidence"] == b["rooted_incidence"]
    )
    assert name(permute(left)) == a and name(permute(right)) == b
    assert name(asymmetric([(-x, y, z) for x, y, z in p])) == a
    assert name(record(p)) == name(record((p[0], *p[:0:-1])))
    # A pendant tree can be made still smaller while preserving the integer grid.
    r = record(p, "branches")
    assert name(r) == name(permute(r))
    # Subdivision of a six-stick trefoil yields a seven-stick trefoil with no curl split.
    refined = [tuple(2 * v for v in k) for k in TREFOIL]
    refined.insert(
        1, tuple((a + b) // 2 for a, b in zip(refined[0], refined[1], strict=True))
    )
    for row in (refined, refined[::-1]):
        assert name(asymmetric(row))["component"] == 0
        assert name(asymmetric(row))["ambient_knot"] == "left-trefoil"
    assert name(asymmetric(refined)) == name(asymmetric(refined[::-1]))
    rational = {**left, "xyz": [[f"{x}/999" for x in pt] for pt in left["xyz"]]}
    assert name(rational) == a
    print(
        "Chiral marking of the seven-edge figure-eight gives two fixed-segment classes, each identical to its mirror."
    )


def check_centers():
    # Adjacent centres. Atom 0 lies on the triangle; atom 3 heads a pendant tree.
    r = {
        "vertex": ["C", "N", "O", "C", "F", "Cl", "Br", "I"],
        "bonds": [
            (0, 1, "1"),
            (1, 2, "1"),
            (2, 0, "1"),
            (0, 3, "1"),
            (0, 4, "1"),
            (3, 5, "1"),
            (3, 6, "1"),
            (3, 7, "1"),
        ],
        "xyz": [
            (0, 0, 0),
            (2, 0, 0),
            (0, 3, 0),
            (0, 0, 1),
            (-2, -3, -4),
            (2, 0, 3),
            (-1, 2, 3),
            (-1, -2, 3),
        ],
    }
    # Independent four-minor and barycentric tests agree on each ordering.
    emitted = {
        tuple(row) for _, row in tetrahedral_relations(r["xyz"], r["bonds"], (0, 3))
    }
    for h, ns in ((0, (1, 2, 3, 4)), (3, (0, 5, 6, 7))):
        for perm in permutations(ns):
            assert ((h, *perm) in emitted) == (tetrahedral_sign(r["xyz"], h, perm) > 0)
    reflected = {**r, "xyz": [(-x, y, z) for x, y, z in r["xyz"]]}
    inverted = {**r, "xyz": list(r["xyz"])}
    inverted["xyz"][5], inverted["xyz"][6] = inverted["xyz"][6], inverted["xyz"][5]
    assert name(r) == name(reflected) == name(inverted)
    for subset in ([0], [3], [0, 3]):
        forms = [{**z, "tetrahedral_centers": subset} for z in (r, reflected, inverted)]
        keys = list(map(name, forms))
        assert keys[0] != keys[1]
        assert (keys[0] == keys[2]) == (3 not in subset)
        assert all(k == name(permute(z)) for k, z in zip(keys, forms, strict=True))
    bad = [
        {**r, "tetrahedral_centers": [1]},
        {**r, "tetrahedral_centers": [-1]},
        {**r, "tetrahedral_centers": [0, 0]},
    ]
    for end in ((2, 3, -1), (1, 1, 0), (1, 1, 1), (1, 1, -1)):
        xyz = r["xyz"].copy()
        xyz[4] = end
        bad.append({**r, "xyz": xyz, "tetrahedral_centers": [0]})
    for z in bad:
        try:
            name(z)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid tetrahedral centre accepted")
    # A proper atom correspondence can absorb inversion if two terminal ligands are identical.
    symmetric = {**r, "vertex": r["vertex"].copy(), "tetrahedral_centers": [3]}
    symmetric["vertex"][6] = symmetric["vertex"][5]
    assert name(symmetric) == name({**symmetric, "xyz": inverted["xyz"]})
    print(
        "Ring and pendant tetrahedral centres preserve independent signed configurations; invalid centres rejected."
    )


FIGURE_EIGHT = (
    (-12, 0, 6),
    (6, 0, 6),
    (-2, 4, 4),
    (-3, 6, -24),
    (6, -6, 42),
    (0, -6, 0),
    (0, 12, 0),
)
DATA = ROOT / "docs/papers/data/short-ring-motion"


def halogenated(p):
    r = record(p)
    n = len(p)
    u, v = sub(p[1], p[0]), sub(p[-1], p[0])
    normal = cross(u, v)
    w = tuple(x // gcd(*normal) for x in normal)
    z = tuple(-i - j - k for i, j, k in zip(u, v, w, strict=True))
    r["vertex"] += ["F", "Cl"]
    r["bonds"] += [(0, n, "single"), (0, n + 1, "single")]
    r["xyz"] += [
        tuple(a + b for a, b in zip(r["xyz"][0], q, strict=True)) for q in (w, z)
    ]
    r["tetrahedral_centers"] = [0]
    return r


def standard_ids(r):
    m = Chem.RWMol()
    for a in r["vertex"]:
        m.AddAtom(Chem.Atom(a))
    for i, j, _ in r["bonds"]:
        m.AddBond(i, j, Chem.BondType.SINGLE)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    c = Chem.Conformer(len(r["xyz"]))
    for i, pt in enumerate(r["xyz"]):
        c.SetAtomPosition(i, list(map(float, pt)))
    m.AddConformer(c)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    assert not any(a.HasProp("_CIPCode") for a in m.GetAtoms())
    return Chem.MolToSmiles(m), Chem.MolToInchi(m), Chem.MolToInchiKey(m)


def check_halogenated():
    for label, ring in (("hexagon", TREFOIL), ("heptagon", FIGURE_EIGHT)):
        ref = halogenated(ring)
        swap = {**ref, "xyz": [*ref["xyz"][:-2], *ref["xyz"][-2:][::-1]]}
        mirror = {**ref, "xyz": [(-x, y, z) for x, y, z in ref["xyz"]]}
        rows = (ref, swap, mirror)
        for suffix, r in zip(("a", "b"), rows[:2], strict=True):
            saved = json.loads(
                (DATA / f"geminal-F-Cl-{label}-{suffix}.json").read_text()
            )
            assert name(saved) == name(r)
        strict = list(map(name, rows))
        loose = [name({**r, "tetrahedral_centers": []}) for r in rows]
        pl = [
            pl_name(
                {**r, "relations": tetrahedral_relations(r["xyz"], r["bonds"], [0])}
            )
            for r in rows
        ]
        assert len({standard_ids(r) for r in rows}) == 1
        assert pl[0] == pl[1] and loose[0] == loose[1] and strict[0] != strict[1]
        assert strict[0]["rooted_incidence"] == strict[1]["rooted_incidence"]
        assert strict[0]["component"] == -strict[1]["component"] != 0
        assert all(k == name(permute(r)) for r, k in zip(rows, strict, strict=True))
        if label == "heptagon":
            assert pl[0] == pl[2] and loose[0] == loose[2]
            assert strict[1] == strict[2] and strict[0] != strict[2]
        else:
            assert (
                strict[0]["ambient_knot"] == strict[1]["ambient_knot"] == "left-trefoil"
            )
            assert strict[2]["ambient_knot"] == "right-trefoil"
        same = [{**r, "vertex": [*r["vertex"][:-2], "F", "F"]} for r in rows[:2]]
        assert name(same[0]) == name(same[1])
        print(
            label,
            "geminal F/Cl",
            standard_ids(ref)[2],
            "zero atom CIP labels; strict classes",
            tuple(k["component"] for k in strict),
        )


if __name__ == "__main__":
    check_hexagons()
    check_heptagons()
    check_centers()
    check_halogenated()
    random_check()
