"""Test the saturated cactus port inverse against actual atom bijections and Rule 1a.

The data set is the repository's complete list of unlabelled six-vertex graphs.
On each connected valence-admissible heavy skeleton use all carbon, or replace
one admissible vertex by neutral N or O. Test all pairs of heavy neighbours
of every remaining carbon. An independent enumeration of cycles detects cactus
admission after selecting the two exterior components.
"""
import argparse
from collections import Counter
import csv
from itertools import combinations, permutations
from pathlib import Path
import sys

from rdkit import Chem

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_rule1a_reporter import compare_carriers
from cactus_port_equivalence import cactus_exchange


def scaffold(code):
    assert len(code) == 4 and code[0] == "E"
    bits = "".join(format(ord(c) - 63, "06b") for c in code[1:])
    possible = [(i, j) for j in range(6) for i in range(j)]
    return {edge for edge, bit in zip(possible, bits) if bit == "1"}


def is_cactus(edges, focus, pair):
    adj = [set() for _ in range(6)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    include = {focus}
    stack = list(pair)
    while stack:
        x = stack.pop()
        if x not in include:
            include.add(x)
            stack.extend(adj[x] - include)
    # In a cactus an edge belongs to at most one simple cycle. Count alternate
    # simple paths between its ends after deleting that edge.
    for i, j in edges:
        if i not in include or j not in include:
            continue
        todo = [(i, (i,))]
        paths = 0
        while todo:
            x, path = todo.pop()
            for y in (adj[x] & include) - set(path):
                if (x, y) == (i, j):
                    continue
                if y == j:
                    paths += 1
                    if paths > 1:
                        return False
                else:
                    todo.append((y, (*path, y)))
    return True


def main(path, out):
    with path.open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    assert len(rows) == 156
    # Partition all 2^15 labelled six-vertex graphs by the action of S6.
    # Orbit disjointness plus the total size proves the fixture is exhaustive.
    relabelings = list(permutations(range(6)))
    positions = {edge: i for i, edge in enumerate(combinations(range(6), 2))}
    covered = set()
    counts = Counter()
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("graph6", "elements", "focus", "A", "B", "cactus", "exchange", "rule1a"))
    for row in rows:
        edges = scaffold(row["graph6"])
        orbit = {sum(1 << positions[tuple(sorted((p[i], p[j])))] for i, j in edges)
                 for p in relabelings}
        assert covered.isdisjoint(orbit)
        covered.update(orbit)
        component = {0}
        for _ in range(5):
            component.update(v for edge in edges if component.intersection(edge) for v in edge)
        if len(component) != 6 or any(sum(i in e for e in edges) > 4 for i in range(6)):
            continue
        autos = [p for p in relabelings if all(
            tuple(sorted((p[i], p[j]))) in edges for i, j in edges)]
        assert len(autos) == int(row["automorphisms"])
        neighbors = [sorted(j if i == x else i for i, j in edges if x in (i, j))
                     for x in range(6)]
        decorations = [([6]*6, autos)]
        for x, adj in enumerate(neighbors):
            for z, capacity in ((7, 3), (8, 2)):
                if len(adj) <= capacity:
                    elements = [6]*6
                    elements[x] = z
                    decorations.append((elements, [p for p in autos if p[x] == x]))
        for elements, maps in decorations:
            rw = Chem.RWMol()
            for z in elements:
                rw.AddAtom(Chem.Atom(z))
            for i, j in sorted(edges):
                rw.AddBond(i, j, Chem.BondType.SINGLE)
            mol = rw.GetMol()
            Chem.SanitizeMol(mol)
            for root, adj in enumerate(neighbors):
                if elements[root] != 6:
                    continue
                for a, b in combinations(adj, 2):
                    allowed = is_cactus(edges, root, (a, b))
                    expected = any(p[root] == root and p[a] == b for p in maps)
                    result = cactus_exchange(mol, root, (a, b))
                    assert result == (expected if allowed else None)
                    if allowed:
                        first = compare_carriers(mol, root, (a, b))
                        assert (first.status == "rule_1a_tie") == expected
                    counts[allowed, expected] += 1
                    writer.writerow((row["graph6"], "".join(Chem.GetPeriodicTable().GetElementSymbol(z)
                                                            for z in elements),
                                     root, a, b, allowed, expected, first.status if allowed else ""))
    assert len(covered) == 2**15
    assert counts == {(False, False): 5486, (False, True): 1022,
                      (True, False): 1378, (True, True): 202}
    print("Cactus admission, physical exchange and count", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=ROOT/"docs/papers/data/six-vertex-motion/census.tsv")
    parser.add_argument("--export", type=Path, required=True)
    args = parser.parse_args()
    with args.export.open("w", newline="") as out:
        main(args.source, out)
