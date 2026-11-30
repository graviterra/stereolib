"""Enumerate connected carbon skeletons and attach ethylidene at every cyclic CH2."""

import argparse
import json
from itertools import combinations
from pathlib import Path

from rdkit import Chem


def augment(previous):
    """Every connected graph with >1 vertex has a vertex whose deletion preserves connectivity."""
    unique = {}
    for graph in previous.values():
        available = [a.GetIdx() for a in graph.GetAtoms() if a.GetDegree() < 4]
        for degree in range(1, min(4, len(available)) + 1):
            for neighbors in combinations(available, degree):
                candidate = Chem.RWMol(graph)
                new = candidate.AddAtom(Chem.Atom(6))
                for neighbor in neighbors:
                    candidate.AddBond(new, neighbor, Chem.BondType.SINGLE)
                Chem.SanitizeMol(candidate)
                smiles = Chem.MolToSmiles(candidate)
                if smiles not in unique:
                    unique[smiles] = candidate.GetMol()
    return unique


def exchange_exists(graph, root, a, b):
    """Backtrack over bijections preserving every heavy-atom edge and nonedge."""
    neighbors = [set(n.GetIdx() for n in atom.GetNeighbors()) for atom in graph.GetAtoms()]

    def extend(mapping):
        if len(mapping) == len(neighbors):
            return True
        remaining = set(range(len(neighbors))) - mapping.keys()
        source = max(remaining, key=lambda i: len(neighbors[i] & mapping.keys()))
        for target in range(len(neighbors)):
            if target in mapping.values() or len(neighbors[target]) != len(neighbors[source]):
                continue
            if all((i in neighbors[source]) == (j in neighbors[target]) for i, j in mapping.items()):
                if extend({**mapping, source: target}):
                    return True
        return False

    return extend({root: root, a: b, b: a})


def on_cycle(graph, root, a, b):
    visited = {root, a}
    frontier = [a]
    while frontier:
        source = frontier.pop()
        for atom in graph.GetAtomWithIdx(source).GetNeighbors():
            target = atom.GetIdx()
            if target == b:
                return True
            if target not in visited:
                visited.add(target)
                frontier.append(target)
    return False


def attachments(graph):
    Chem.SanitizeMol(graph)
    seen = set()
    for atom in graph.GetAtoms():
        if atom.GetDegree() != 2:
            continue
        p = atom.GetIdx()
        a, b = (v.GetIdx() for v in atom.GetNeighbors())
        if not on_cycle(graph, p, a, b):
            continue
        new = Chem.RWMol(graph)
        q = new.AddAtom(Chem.Atom(6))
        methyl = new.AddAtom(Chem.Atom(6))
        new.AddBond(p, q, Chem.BondType.DOUBLE)
        new.AddBond(q, methyl, Chem.BondType.SINGLE)
        Chem.SanitizeMol(new)
        smiles = Chem.MolToSmiles(new)
        if smiles in seen:
            continue
        seen.add(smiles)
        molecule = Chem.AddHs(new)
        yield dict(n=graph.GetNumAtoms(), p=p, q=q, a=a, b=b, smiles=smiles,
                   exchange=exchange_exists(graph, p, a, b),
                   z=[v.GetAtomicNum() for v in molecule.GetAtoms()],
                   edges=[[e.GetBeginAtomIdx(), e.GetEndAtomIdx(), int(e.GetBondTypeAsDouble())]
                          for e in molecule.GetBonds()])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--carbons", type=int, default=8)
    args = parser.parse_args()
    if args.carbons < 3:
        parser.error("at least three carbons are required for a ring")
    previous = {"C": Chem.MolFromSmiles("C")}
    with args.output.open("x") as output:
        for n in range(2, args.carbons + 1):
            previous = augment(previous)
            count = 0
            for graph in previous.values():
                for case in attachments(graph):
                    output.write(json.dumps(case) + "\n")
                    count += 1
            print(n, len(previous), count)


if __name__ == "__main__":
    main()
