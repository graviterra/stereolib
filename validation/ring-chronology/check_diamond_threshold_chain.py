"""Exact heavy-atom checks for a labelled chain of bridged twelve-rings.

The carbon coordinates are fixed. Hydrogens are implicit and do not enter
the contact screen. Cartesian tuples are in pm / sqrt(3), so every squared
distance in the regression is three times the physical squared distance.
"""

import argparse
import sys
from itertools import combinations, pairwise, product
from math import sqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from diamond_cycle import orientation
from diamond_geometry import add, neighbors, xyz

A, B, C, D = neighbors((0, 0, 0, 0))
CC, CCL, CF, CUTOFF = 154, 176, 135, 240


def scale(k, point):
    return tuple(k * x for x in point)


def delta(p, q):
    return add(p, scale(-1, q))


def norm2(v):
    return sum(x * x for x in v)


def chain(n):
    """Build the intended edges, then check against the induced diamond graph."""
    if n < 2:
        raise ValueError("need at least two active sites")
    graph = {}

    def bond(left, right):
        graph.setdefault(left, set()).add(right)
        graph.setdefault(right, set()).add(left)

    def rail(axis):
        for j in range(2 * n - 2):
            vertex = add(scale(j, delta(A, B)), axis)
            yield vertex
            yield delta(vertex, B)
        yield add(scale(2 * n - 2, delta(A, B)), axis)

    top, bottom = list(rail(C)), list(rail(D))
    for row in (top, bottom):
        for left, right in pairwise(row):
            bond(left, right)
    active = [scale(2 * i, delta(A, B)) for i in range(n)]
    for i, p in enumerate(active):
        b, c = top[4 * i], bottom[4 * i]
        bond(p, b)
        bond(p, c)
        bond(b, delta(b, D))  # methyl carbon on just one arm
        assert len(graph[b]) == len(graph[c]) + 1
    for i in range(n - 1):
        j = 4 * i
        ring = [active[i], *top[j : j + 5], active[i + 1], *reversed(bottom[j : j + 5])]
        assert len(set(ring)) == 12
        assert all(
            graph[v] & set(ring) == {ring[k - 1], ring[(k + 1) % 12]}
            for k, v in enumerate(ring)
        )
    assert len(graph) == 10 * n - 6
    for v, row in graph.items():
        assert row == set(neighbors(v)) & graph.keys()

    # Key carbons by their lattice sites and terminals by (site number, element).
    positions = {v: (scale(CC, xyz(v)),) for v in graph}
    for i, v in enumerate(active):
        start = positions[v][0]
        for symbol, length, axes in (("Cl", CCL, (B, A)), ("F", CF, (A, B))):
            atom = (i, symbol)
            bond(v, atom)
            positions[atom] = tuple(add(start, scale(length, xyz(a))) for a in axes)
        arms = [positions[add(v, axis)][0] for axis in (C, D)]
        signs = [
            orientation(start, [positions[i, "Cl"][bit], positions[i, "F"][bit], *arms])
            for bit in (0, 1)
        ]
        assert signs[0] == -signs[1] != 0
    return graph, positions, active


def check(n):
    graph, positions, _ = chain(n)
    for v, row in graph.items():
        assert 1 <= len(row) <= 4
        if len(row) < 2:
            continue
        for bit in (0, 1):
            vectors = [
                delta(
                    positions[u][bit] if len(positions[u]) == 2 else positions[u][0],
                    positions[v][0],
                )
                for u in row
            ]
            for a, b in combinations(vectors, 2):
                dot = sum(x * y for x, y in zip(a, b, strict=True))
                assert dot < 0 and 9 * dot**2 == norm2(a) * norm2(b)

    failing = set()
    minimum = None
    for u, v in combinations(positions, 2):
        if u in graph[v] or graph[u] & graph[v]:
            continue
        for (x, p), (y, q) in product(enumerate(positions[u]), enumerate(positions[v])):
            d2 = norm2(delta(p, q))
            if d2 < 3 * CUTOFF**2:
                assert d2 == 8 * (2 * CC - CCL) ** 2
                failing.add((u, v, x, y))
            elif minimum is None or d2 < minimum:
                minimum = d2
    assert failing == {((i, "Cl"), (i + 1, "Cl"), 1, 0) for i in range(n - 1)}
    assert minimum == 2 * (4 * CC - 311) ** 2 + 41**2
    for i, j in combinations(range(n), 2):
        readings = [
            norm2(delta(positions[i, "F"][x], positions[j, "Cl"][y]))
            for x, y in product((0, 1), repeat=2)
        ]
        assert readings == [
            2 * (4 * CC * (j - i) + shift) ** 2 + 41**2
            for shift in (-311, 41, -41, 311)
        ]
        assert len(set(readings)) == 4
    if n <= 10:
        survivors = {
            word
            for word in product((0, 1), repeat=n)
            if all((word[u[0]], word[v[0]]) != (x, y) for u, v, x, y in failing)
        }
        assert survivors == {(0,) * k + (1,) * (n - k) for k in range(n + 1)}


def readback(n):
    """Reassign from rounded V3000 coordinates, ignoring any input stereo tags."""
    from rdkit import Chem

    graph, positions, active = chain(n)
    mol = Chem.RWMol()
    indices = {v: mol.AddAtom(Chem.Atom("C" if len(v) == 4 else v[1])) for v in graph}
    for v, row in graph.items():
        for u in sorted(row, key=indices.get):
            if indices[v] < indices[u]:
                mol.AddBond(indices[v], indices[u], Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    baseline = None
    for word in product((0, 1), repeat=n):
        conf = Chem.Conformer(len(graph))
        for v, options in positions.items():
            p = options[0 if len(options) == 1 else word[v[0]]]
            conf.SetAtomPosition(indices[v], scale(1 / (100 * sqrt(3)), p))
        mol.RemoveAllConformers()
        mol.AddConformer(conf)
        block = Chem.MolToV3KMolBlock(mol)
        reread = Chem.MolFromMolBlock(block)
        assert reread is not None and reread.GetConformer().Is3D()
        Chem.RemoveStereochemistry(reread)
        Chem.AssignStereochemistryFrom3D(reread)
        Chem.AssignCIPLabels(reread)
        labels = "".join(
            reread.GetAtomWithIdx(indices[v]).GetProp("_CIPCode") for v in active
        )
        if baseline is None:
            baseline = labels
            assert labels == "R" * n
        assert labels == "".join(
            ("S" if label == "R" else "R") if bit else label
            for bit, label in zip(word, baseline, strict=True)
        )
    return baseline


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--rdkit", action="store_true", help="also check V3000 coordinate readback"
    )
    args = parser.parse_args()
    for size in (*range(2, 11), 27):
        check(size)
    print(
        "Bridged diamond chains verified at n = 2 through 10 and 27 (heavy atoms only)."
    )
    if args.rdkit:
        for size in range(2, 7):
            print(
                f"n={size}  {2**size} V3000 readbacks  all-zero labels {readback(size)}"
            )
