"""Exact comparison of fixed and adaptive distances after a contact restriction.

A synthetic cyclopentane, with all atoms labelled, has five independent
reflection choices at the supplied grid. Use every pair of atom labels
as a possible distance measurement. No image is used. A uniform illustrative
cutoff for pairs separated by at least three bonds removes 16 of 32 shapes.
The cutoff is a geometric test, not a model of element-specific repulsion.
"""

import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import sqrt
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import AllChem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_all_view_molecules import cip
from clique_tree_distances import panel
from stereo_all_views import cross, dot, sub

GROUPS = [("F", "Cl"), ("Cl", "Br"), ("Cl", "I"), ("F", "Br"), ("Br", "I")]
SCALE = 10000
LIMIT = 27500


def molecule():
    m = Chem.RWMol()
    for _ in GROUPS:
        m.AddAtom(Chem.Atom("C"))
    for i in range(5):
        m.AddBond(i, (i + 1) % 5, Chem.BondType.SINGLE)
    for i, group in enumerate(GROUPS):
        for name in group:
            m.AddBond(i, m.AddAtom(Chem.Atom(name)), Chem.BondType.SINGLE)
        m.GetAtomWithIdx(i).SetChiralTag(Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    return m


def embed(mol):
    p = AllChem.ETKDGv3()
    p.randomSeed = 8183
    p.maxIterations = 100
    p.useRandomCoords = True
    p.numThreads = 1
    assert AllChem.EmbedMolecule(mol, p) == 0
    assert AllChem.MMFFOptimizeMolecule(mol, maxIters=1000) == 0
    return [
        [round(x * SCALE) for x in row] for row in mol.GetConformer().GetPositions()
    ]


def framework():
    return {
        "pieces": [list(range(5))]
        + [[(i - 1) % 5, i, (i + 1) % 5, 2 * i + 5, 2 * i + 6] for i in range(5)],
        "links": [[0, i + 1] for i in range(5)],
    }


def reflected(xyz, mask):
    q = list(xyz)
    for i in range(5):
        if mask >> i & 1:
            origin = xyz[i]
            a = cross(sub(xyz[(i - 1) % 5], origin), sub(xyz[(i + 1) % 5], origin))
            for j in [2 * i + 5, 2 * i + 6]:
                p = xyz[j]
                factor = Fraction(2 * dot(a, sub(p, origin)), dot(a, a))
                q[j] = tuple(x - factor * y for x, y in zip(p, a, strict=True))
    return q


def squared(x, y):
    v = sub(x, y)
    return dot(v, v)


def partition(states, distances):
    groups = {}
    for k in states:
        groups.setdefault(distances[k], []).append(k)
    return groups


def schedule(states, readings):
    """All first readings and all possible second readings, with exact equality."""
    best_fixed = max(
        len({(readings[a][k], readings[b][k]) for k in states})
        for a, b in combinations(readings, 2)
    )
    assert best_fixed == 12
    # One first bit and one independent bit in round one. For the
    # second distance use the two remaining free sites on this branch.
    first = (5, 9)
    branches = []
    for value, group in sorted(partition(states, readings[first]).items()):
        k = group[0]
        second = (12, 14) if k & 1 else (7, 13)
        children = partition(group, readings[second])
        assert len(children) == len(group) == 4
        branches.append(
            {
                "first_angstrom": sqrt(value) / SCALE,
                "next": second,
                "leaves": [
                    [sqrt(v) / SCALE, s[0]] for v, s in sorted(children.items())
                ],
            }
        )
    assert len(branches) == 4
    assert (
        len({tuple(readings[p][k] for p in (first, (12, 14), (7, 13))) for k in states})
        == 16
    )
    return {"first": first, "branches": branches, "best_fixed_two": best_fixed}


def verify(xyz, out):
    mol = molecule()
    mol.AddConformer(Chem.Conformer(15))
    data = framework()
    assert panel(data)["minimum"] == 3
    base = {pair for b in data["pieces"] for pair in combinations(sorted(b), 2)}
    graph = Chem.GetDistanceMatrix(mol)
    pairs = list(combinations(range(15), 2))
    assert base == {(i, j) for i, j in pairs if graph[i, j] <= 2}
    for b in data["pieces"]:
        assert any(
            dot(sub(xyz[i], xyz[j]), cross(sub(xyz[k], xyz[j]), sub(xyz[l], xyz[j])))
            for i, j, k, l in combinations(b, 4)
        )
    qs = [reflected(xyz, k) for k in range(32)]
    readings = {(i, j): [squared(q[i], q[j]) for q in qs] for i, j in pairs}
    assert all(len(set(readings[p])) == 1 for p in base)
    moving = {p: r for p, r in readings.items() if p not in base}
    assert all(len(set(r)) in (2, 4) for r in moving.values())
    excluded = {
        p: [k for k, v in enumerate(r) if v < LIMIT**2]
        for p, r in moving.items()
        if min(r) < LIMIT**2
    }
    assert excluded == {
        (5, 8): [k for k in range(32) if k & 3 == 3],
        (5, 11): [k for k in range(32) if k & 9 == 8],
    }
    minimum = [min(row[k] for row in moving.values()) for k in range(32)]
    states = [k for k in range(32) if minimum[k] >= LIMIT**2]
    assert len(states) == 16 and len({min(k, 31 - k) for k in states}) == 12
    assert all(any((k ^ (1 << i)) in states for k in states) for i in range(5))
    records = []
    for k, q in enumerate(qs):
        block, letters = cip(mol, [[float(v / SCALE) for v in p] for p in q])
        assert set(letters) == set(range(5))
        word = "".join(letters[i] for i in range(5))
        assert word == "".join(
            ("S" if x == "R" else "R") if k >> i & 1 else x
            for i, x in enumerate("SSRSR")
        )
        records.append(
            block
            + f">  <STATE>\n{k}\n\n>  <CIP>\n{word}\n\n>  <ADMISSIBLE>\n{int(k in states)}\n\n$$$$\n"
        )
    if out:
        (out / "cyclopentane.sdf").write_text("".join(records))
        (out / "cyclopentane.json").write_text(json.dumps(xyz, indent=2) + "\n")
        (out / "cliques.json").write_text(json.dumps(data, indent=2) + "\n")
    return {
        "states": states,
        "relative": 12,
        "fixed": 3,
        "adaptive": 2,
        "excluded_max": sqrt(max(v for v in minimum if v < LIMIT**2)) / SCALE,
        "retained_min": sqrt(min(minimum[k] for k in states)) / SCALE,
        "decision_tree": schedule(states, readings),
    }


def threshold(n):
    """A rigid core with n outer atoms. Coordinates doubled for integral tests."""
    centres = [2 * (5 * i + i * i) for i in range(n + 1)]
    options = [(centres[i], centres[i + 1] + 1) for i in range(n)]
    for i, j in combinations(range(n), 2):
        d = [abs(x - y) for x in options[i] for y in options[j]]
        assert len(set(d)) == 4
        assert [k for k, v in enumerate(d) if v < 2] == ([2] if j == i + 1 else [])

    def divide(count):
        if count <= 1:
            return 0
        # Probe at the boundaries of two or three nearly equal intervals.
        return 1 + max(divide((count + j) // 3) for j in range(3))

    depth = divide(n + 1)
    assert 3 ** (depth - 1) < n + 1 <= 3**depth
    return {"leaves": n, "states": n + 1, "fixed": (n + 1) // 2, "adaptive": depth}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--input", type=Path, help="read the saved grid instead of embedding"
    )
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    xyz = json.loads(args.input.read_text()) if args.input else embed(molecule())
    if (
        type(xyz) is not list
        or len(xyz) != 15
        or any(
            type(pt) is not list or len(pt) != 3 or any(type(x) is not int for x in pt)
            for pt in xyz
        )
    ):
        parser.error("expected exactly fifteen integer triples")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    print(
        json.dumps(
            {
                "cyclopentane": verify(xyz, args.export),
                "thresholds": [threshold(n) for n in (2, 8, 26, 80, 242, 728)],
            },
            indent=2,
        )
    )
