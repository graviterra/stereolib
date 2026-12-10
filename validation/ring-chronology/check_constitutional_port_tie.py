"""Compare the graph decision, every rooted atom permutation and the fresh molecular reporter."""
import argparse
from collections import Counter
import csv
from itertools import combinations, permutations
from pathlib import Path
import sys

from rdkit import Chem

from check_cactus_port_inverse import ROOT, scaffold
from alkene_rule1a_reporter import compare_carriers
from constitutional_port_tie import port_equality


def run(source, out, oracle):
    seen = set()
    totals = Counter()
    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
    writer.writerow(("graph6", "elements", "root", "A", "B", "stage", "sphere", "senior", "tie"))
    with source.open() as handle:
        codes = [r["graph6"] for r in csv.DictReader(handle, delimiter="\t")]
    assert len(set(codes)) == len(codes) == 156
    for code in codes:
        edges = scaffold(code)
        neighbors = [sorted(j if i == x else i for i, j in edges if x in (i, j)) for x in range(6)]
        group = {0}
        for _ in range(5):
            group.update(v for e in edges if group.intersection(e) for v in e)
        if len(group) != 6 or max(map(len, neighbors)) > 4:
            continue
        autos = [p for p in permutations(range(6))
                 if all(tuple(sorted((p[i], p[j]))) in edges for i, j in edges)]
        substitutions = [(None, 6)] + [(i, z) for i, ns in enumerate(neighbors)
                                         for z, cap in ((7, 3), (8, 2)) if len(ns) <= cap]
        for site, z in substitutions:
            rw = Chem.RWMol()
            for i in range(6):
                rw.AddAtom(Chem.Atom(z if i == site else 6))
            for i, j in sorted(edges):
                rw.AddBond(i, j, Chem.BondType.SINGLE)
            m = rw.GetMol()
            Chem.SanitizeMol(m)
            exp = Chem.AddHs(m)
            elements = "".join(a.GetSymbol() for a in m.GetAtoms())
            atoms = ",".join(f"{a.GetAtomicNum()}:0" for a in exp.GetAtoms())
            bonds = ",".join(f"{b.GetBeginAtomIdx()}:{b.GetEndAtomIdx()}:1" for b in exp.GetBonds())
            queries = []
            for root, ns in enumerate(neighbors):
                if root == site:
                    continue
                for a, b in combinations(ns, 2):
                    expected = any(p[root] == root and p[a] == b and
                                   (site is None or p[site] == site) for p in autos)
                    verdict = port_equality(m, root, (a, b))
                    assert verdict.tie == verdict.bond_order_exchange == expected
                    if expected:
                        match = dict(zip(verdict.atoms, verdict.image))
                        assert match[root] == root and match[a] == b
                        assert set(match.values()) == set(match)
                        for i, j in match.items():
                            x, y = exp.GetAtomWithIdx(i), exp.GetAtomWithIdx(j)
                            assert x.GetAtomicNum() == y.GetAtomicNum()
                            assert {match[t.GetIdx()] for t in x.GetNeighbors() if t.GetIdx() in match} == {
                                t.GetIdx() for t in y.GetNeighbors() if t.GetIdx() in match}
                    result = compare_carriers(m, root, (a, b), origins=True)
                    assert result.status in ("strict", "strict_centres_1b", "through_centres_1b_tie")
                    assert (result.senior is None) == expected, (code, elements, root, a, b, result)
                    sign = 0 if expected else 1 if a == result.senior else -1
                    queries.append(f"{root}:{a}:{b}:{sign}:{sign}")
                    writer.writerow((code, elements, root, a, b, result.status, result.sphere,
                                     result.senior, int(expected)))
                    totals[result.status] += 1
            if queries:
                seen.add((code, elements))
                if oracle is not None:
                    print(f"{code}-{elements}", atoms, bonds, ";".join(queries), sep="\t", file=oracle)
    assert sum(totals.values()) == 8088 and totals["through_centres_1b_tie"] == 1224
    sodium = Chem.MolFromSmiles("C=C(C(=O)C)C(=O)C.[Na+]")
    assert port_equality(sodium, 1, (2, 5)).tie
    isotope_root = Chem.MolFromSmiles("Br[13C](Cl)(CC1=CC(=O)C=CC1=O)CC1=CC(=O)C=CC1=O.n1ccccc1")
    assert port_equality(isotope_root, 1, (3, 12), isotopes=True).tie
    print(len(seen), "decorated graphs;", sorted(totals.items()))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    from contextlib import nullcontext

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=ROOT/"docs/papers/data/six-vertex-motion/census.tsv")
    parser.add_argument("--table", type=Path, required=True)
    parser.add_argument("--queries", type=Path)
    args = parser.parse_args()
    with args.table.open("w", newline="") as out, (args.queries.open("w") if args.queries else nullcontext()) as q:
        run(args.source, out, q)
