"""Exact straight-bond paths for arbitrary parallel two-edge paths and strict K2,4 controls."""

import json
import sys
from fractions import Fraction as Q
from itertools import combinations, pairwise, product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import embedded
from check_diether_diamond_symmetries import verify_path
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler
from two_pole_ring_motion import (
    bonds,
    four_bridge_component,
    four_bridge_name,
    integral_frames,
    normalized_path,
)

DATA = ROOT / "docs/papers/data/four-bridge-motion"


def check_paths():
    rng = Random(117)
    cases = [
        (
            [
                (0, 0, 0),
                (0, 0, 4),
                (0, 0, 1),
                (1, 0, 2),
                (2, 0, 2),
                (-5, 0, 2),
                (2, 1, 9),
            ],
            False,
        )
    ]
    for n in (1, 2, 3, 4, 8, 14):
        for direct in (False, True):
            # Same and opposite pages, and bridge atoms above/below the pole axial range.
            pts = [(1, 0, 1), (1, 0, 8)] + [
                (1 + i * i, i * (-1) ** i, rng.randrange(-30, 60))
                for i in range(1, n + 1)
            ]
            cases.append((pts, direct))
    total = 0
    for p, d in cases:
        rows = normalized_path(p, direct=d)
        assert rows[-1] == [
            (0, 0, 0),
            (0, 0, 1),
            *((j, 0, Q(1, 2)) for j in range(1, len(p) - 1)),
        ]
        frames = integral_frames(rows)
        for a, b in pairwise(frames):
            verify_path(a, b, bonds(len(p) - 2, d))
            total += 1
    for p, d in (([(0, 0, 0), (0, 0, 4), (0, 0, 5)], False), (cases[0][0], True)):
        try:
            normalized_path(p, direct=d)
        except ValueError:
            pass
        else:
            raise AssertionError("overlapping input accepted")
    print(
        f"Exact tests certified {total} complete waypoint intervals, including collinear, shared-page and direct-bond inputs."
    )


V = ((0, 0, 0), (20, 0, 0), (0, 20, 0), (0, 0, 20))


def example(low, mirrored=False):
    a = (5, 5, 5)
    b = tuple(3 if i in low else 7 for i in (1, 2, 3))
    xyz = [a, b, *V]
    return {
        "vertex": ["C", "C", "13C", "13C", "C", "C"],
        "bonds": [(i, j, "single") for i, j in bonds(4)],
        "xyz": [(-x if mirrored else x, y, z) for x, y, z in xyz],
        "tetrahedral_centers": [0, 1],
    }


def standard(r):
    m = Chem.RWMol()
    for v in r["vertex"]:
        a = Chem.Atom("C")
        if v == "13C":
            a.SetIsotope(13)
        m.AddAtom(a)
    for i, j, _ in r["bonds"]:
        m.AddBond(i, j, Chem.BondType.SINGLE)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    c = Chem.Conformer(6)
    for i, p in enumerate(r["xyz"]):
        c.SetAtomPosition(i, list(map(float, p)))
    m.AddConformer(c)
    Chem.AssignStereochemistryFrom3D(m)
    rdCIPLabeler.AssignCIPLabels(m)
    assert not any(a.HasProp("_CIPCode") for a in m.GetAtoms())
    return Chem.MolToInchi(m), Chem.MolToInchiKey(m), Chem.MolToSmiles(m)


def check_four():
    rows = [example(low, m) for low in combinations(range(4), 2) for m in (False, True)]
    assert len({four_bridge_component(r["xyz"]) for r in rows}) == 12
    for r in rows:
        p = r["xyz"]
        sign, low = four_bridge_component(p)
        embedded(p, bonds(4))
        assert four_bridge_component([p[1], p[0], *p[2:]]) == (
            sign,
            tuple(i for i in range(4) if i not in low),
        )
    names = [json.dumps(four_bridge_name(r)) for r in rows]
    assert len(set(names)) == 3
    for labels in ([], [0], [2]):
        colours = ["13C" if i in labels else "C" for i in range(6)]
        assert (
            len({json.dumps(four_bridge_name({**r, "vertex": colours})) for r in rows})
            == 1
        )
    rng = Random(209)
    for r, key in zip(rows, names, strict=True):
        order = list(range(6))
        rng.shuffle(order)
        ix = {v: i for i, v in enumerate(order)}
        ren = {
            "vertex": [r["vertex"][j] for j in order],
            "xyz": [r["xyz"][j] for j in order],
            "bonds": [(ix[j], ix[i], v) for i, j, v in reversed(r["bonds"])],
            "tetrahedral_centers": [ix[i] for i in r["tetrahedral_centers"]],
        }
        assert json.dumps(four_bridge_name(ren)) == key
    for i, low in enumerate(combinations(range(4), 2)):
        assert (names[2 * i] == names[2 * i + 1]) == (len(set(low) & {0, 1}) != 1)
    assert len(set(map(standard, rows))) == 1
    for label, idx in (("same-pair", 0), ("split", 2), ("split-mirror", 3)):
        saved = json.loads((DATA / f"{label}.json").read_text())
        assert four_bridge_name(saved) == four_bridge_name(rows[idx])
    # Independently classify all grid positions of B in the open tetrahedron
    # against the generic 3D bond-intersection predicate, including exact ratio ties.
    a = (5, 5, 5)
    hits = bad = 0
    for x, y, z in product(range(1, 14), repeat=3):
        b = (x, y, z)
        if sum(b) >= 20:
            continue
        p = [a, b, *V]
        try:
            embedded(p, bonds(4))
        except ValueError:
            admissible = False
        else:
            admissible = True
        try:
            four_bridge_component(p)
        except ValueError:
            assert not admissible
            bad += 1
        else:
            assert admissible
            hits += 1
    assert hits and bad
    print(
        f"K2,4: {hits} embedded and {bad} forbidden grid configurations. Twelve labelled states reduce to one achiral class and an enantiomer pair with two bridge isotopes."
    )
    print("All share:", standard(rows[0]))


if __name__ == "__main__":
    check_paths()
    check_four()
