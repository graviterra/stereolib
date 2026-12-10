"""Exact count of unfolded occurrences at reducing C1 on cyclic aldohexopyranose trees."""

import sys
from itertools import product
from pathlib import Path
from random import Random

from check_glucopyranose_tree_cip import network_molecule
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from polycyclic_alkene_priority import read_tetrahedral


def check(n, edges, flips=()):
    m, ids = network_molecule(n, edges, flips, [])
    pos = ids[0, 5]
    result = read_tetrahedral(m, pos)
    rdCIPLabeler.AssignCIPLabels(m)
    assert result.descriptor == m.GetAtomWithIdx(pos).GetProp("_CIPCode")
    depth = [0] * n
    for v, p, _ in edges:
        depth[v] = depth[p] + 1
    expected = 45 + 43 * sum(2**d for d in depth[1:])
    assert result.states == 16 * n + 2
    assert result.unfolded_occurrences == expected, (edges, expected, result)
    return m, result


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    slots = (2, 3, 4, 6)
    samples = 0
    for n in range(1, 5):
        choices = [[(i, p, s) for p in range(i) for s in slots] for i in range(1, n)]
        for edges in product(*choices):
            if len({(p, s) for _, p, s in edges}) != len(edges):
                continue
            check(n, edges)
            samples += 1
    print(
        samples, "topologically numbered realizable linkage lists through four residues"
    )
    rng = Random(56718)
    for n in range(2, 43):
        available = [(0, s) for s in slots]
        edges = []
        for v in range(1, n):
            p, s = available.pop(rng.randrange(len(available)))
            edges.append((v, p, s))
            available.extend((v, s) for s in slots)
        flips = [(v, j) for v in range(n) for j in range(1, 6) if rng.randrange(2)]
        check(n, edges, flips)
    for linear in (True, False):
        n = 127
        edges = [
            (i, i - 1 if linear else (i - 1) // 2, 4 if linear or i % 2 else 6)
            for i in range(1, n)
        ]
        m, r = check(n, edges)
        assert r.states == 2034
        assert r.unfolded_occurrences == (
            43 * 2**n - 41 if linear else 45 + 43 * ((n + 1) ** 2 - 4) // 3
        )
        print(
            "linear" if linear else "perfect binary",
            n,
            "residues",
            Chem.AddHs(m).GetNumAtoms(),
            "explicit atoms",
            r.states,
            "stored states",
            r.unfolded_occurrences,
            "unfolded occurrences",
            r.descriptor,
        )
    n = 127
    _, q = check(n, [(i, (i - 1) // 4, slots[(i - 1) % 4]) for i in range(1, n)])
    assert q.unfolded_occurrences == 54053
    print(
        "breadth-first four-branched tree",
        q.states,
        "stored states",
        q.unfolded_occurrences,
        "unfolded occurrences",
    )
    print("41 additional randomly branched and epimerized linkage trees passed")


if __name__ == "__main__":
    main()
