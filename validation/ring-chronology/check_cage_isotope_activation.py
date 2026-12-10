"""Count sites with four distinct fresh ligand priorities in singly labelled carbon cages.

Coordinates describe ideal convex configurations. Full RDKit descriptors may
also depend on stereochemical rules after Rule 2. The graph calculation here
counts only sites resolved through the constitutional and mass prefix.
"""
import argparse
from collections import Counter
import csv
from itertools import combinations, product
from math import cos, dist, pi, sin, sqrt
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from constitutional_port_tie import port_equality
from isotope_priority_key import carrier_keys


def dodecahedron():
    phi = (1 + sqrt(5)) / 2
    points = list(product((-1, 1), repeat=3))
    for s, t in product((-1, 1), repeat=2):
        xyz = (0, s / phi, t * phi)
        points.extend([xyz[k:] + xyz[:k] for k in range(3)])
    edges = [e for e in combinations(range(20), 2)
             if abs(dist(points[e[0]], points[e[1]]) - 2 / phi) < 1e-8]
    return points, edges


def prism(n):
    radius = 1 / (2 * sin(pi / n))
    points = [(radius * cos(2 * pi * i / n), radius * sin(2 * pi * i / n), z)
              for z in (-0.5, 0.5) for i in range(n)]
    edges = [(level + i, level + (i+1) % n) for i in range(n) for level in (0, n)]
    return points, edges + [(i, i+n) for i in range(n)]


def cage(points, edges):
    rw = Chem.RWMol()
    for _ in points:
        rw.AddAtom(Chem.Atom(6))
    for i, j in edges:
        rw.AddBond(i, j, Chem.BondType.SINGLE)
    m = rw.GetMol()
    Chem.SanitizeMol(m)
    c = Chem.Conformer(m.GetNumAtoms())
    for i, pt in enumerate(points):
        c.SetAtomPosition(i, pt)
    c.Set3D(True)
    m.AddConformer(c)
    # Convex vertices have three inward bonds. A radial outward H completes
    # the tetrahedron on the outside of the convex hull.
    with_h = Chem.AddHs(m)
    coords = with_h.GetConformer()
    for i, center in enumerate(points):
        h, = [a.GetIdx() for a in with_h.GetAtomWithIdx(i).GetNeighbors() if a.GetAtomicNum() == 1]
        length = sqrt(sum(v*v for v in center))
        coords.SetAtomPosition(h, tuple(v*(1+0.8/length) for v in center))
    Chem.AssignAtomChiralTagsFromStructure(with_h, replaceExistingTags=True)
    return m, with_h


def study(name, points, edges, expected, full, extra=(), writer=None):
    graph, framed = cage(points, edges)
    n = len(points)
    group = graph.GetSubstructMatches(graph, uniquify=False, maxMatches=1000)
    assert len(group) < 1000 and set(p[0] for p in group) == set(range(n))
    rows = []
    for marks, strict_count, mirror in (((), 0, True), ((0,), expected, True), *extra):
        m = Chem.Mol(framed)
        for mark in marks:
            m.GetAtomWithIdx(mark).SetIsotope(13)
        acts = [p for p in group if {p[i] for i in marks} == set(marks)]
        active = []
        for root in range(n):
            ports = [a.GetIdx() for a in graph.GetAtomWithIdx(root).GetNeighbors()]
            at_root = [p for p in acts if p[root] == root]
            classes = {frozenset(p[a] for p in at_root) for a in ports}
            for a, b in combinations(ports, 2):
                by_map = any(p[a] == b for p in at_root)
                assert port_equality(m, root, (a, b), zero_duplicate_mass=True).tie == by_map
            active.append(len(classes) == 3)
        assert sum(active) == strict_count, (name, marks, active)
        for a in m.GetAtoms():
            if a.HasProp("_CIPCode"):
                a.ClearProp("_CIPCode")
        labels = ["unresolved through 2" if not flag else "unchecked" for flag in active]
        if full:
            for i in range(n):
                if not active[i]:
                    continue
                atom = m.GetAtomWithIdx(i)
                ports = [a.GetIdx() for a in atom.GetNeighbors()]
                keys = carrier_keys(m, i, ports, policy="zero")
                order = sorted(range(4), key=keys.__getitem__, reverse=True)
                assert all(keys[x] != keys[y] for x, y in combinations(order, 2))
                odd = sum(a > b for a, b in combinations(order, 2)) % 2 == 1
                clockwise = atom.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW
                assert atom.GetChiralTag() in (Chem.ChiralType.CHI_TETRAHEDRAL_CW,
                                              Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
                letter = "R" if clockwise != odd else "S"
                # Select the target without changing any other geometrical tags.
                rdCIPLabeler.AssignCIPLabels(m, atomsToLabel=[i], maxRecursiveIterations=40_000_000)
                assert atom.GetProp("_CIPCode") == letter, (name, i, letter)
                labels[i] = letter
            if mirror and strict_count:
                assert Counter(labels[i] for i in range(n) if active[i]) == Counter(
                    {"R": strict_count//2, "S": strict_count//2})
        for i in range(n):
            distance = len(Chem.GetShortestPath(graph, 0, i))-1 if i else 0
            rows.append((name, ",".join(map(str, marks)) or "-", i, distance, int(active[i]), labels[i]))
        if writer is not None:
            m.SetProp("_Name", f"{name}; carbon-13 sites {marks}")
            m.SetProp("Strict_through_Rule_2", " ".join(f"{i}:{labels[i]}" for i in range(n) if active[i]))
            writer.write(m)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--structures", type=Path, help="write the dodecahedrane coordinate models")
    args = parser.parse_args()
    extra = (((0, 3), 20, False), ((1, 2, 3, 4, 5, 6, 11, 14), 20, True))
    from contextlib import nullcontext
    with Chem.SDWriter(str(args.structures)) if args.structures else nullcontext() as writer:
        rows = study("dodecahedrane", *dodecahedron(), 12, True, extra, writer)
    by_shell = Counter(distance for name, mass, i, distance, strict, label in rows if mass == "0" and strict)
    assert by_shell == {2: 6, 3: 6}
    for n in (3, 4, 5, 6, 7, 8, 9, 10, 13, 20):
        expected = 0 if n == 4 else 2*n - (2 if n % 2 else 4)
        rows.extend(study(f"prism-{n}", *prism(n), expected, n <= 7))
    if args.output:
        with args.output.open("w", newline="") as handle:
            writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
            writer.writerow(("cage", "carbon_13_sites", "carbon", "distance_to_0",
                             "strict_through_rule_2", "whole_RDKit"))
            writer.writerows(rows)
    for case, marks in dict.fromkeys((r[0],r[1]) for r in rows if r[1] != "-"):
        selected = [r for r in rows if (r[0], r[1]) == (case, marks)]
        print(case, marks, sum(r[4] for r in selected), "of", len(selected),
              "sites strict;", sorted(Counter(r[5] for r in selected).items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
