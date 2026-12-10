"""Compare shared 13C probes in a tetracyclic cage and a bicyclic diether family."""

import sys
from collections import Counter
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from polycyclic_alkene_priority import _blocks, _compare, _dag, _graph

CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW
# The frame is U, V, F, Cl in bond insertion order. CW and senior U give S.
W, U, V, A, B = range(5)


def make_graph(elements, edges):
    graph = Chem.RWMol()
    for z in elements:
        graph.AddAtom(Chem.Atom(z))
    for u, v in edges:
        graph.AddBond(u, v, Chem.BondType.SINGLE)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    return mol


def cage():
    edges = [(W, U), (W, V), (W, 11), (W, 12)]
    for arm, linker, target in (
        (U, 5, A), (U, 6, A), (U, 7, B),
        (V, 8, B), (V, 9, B), (V, 10, A),
    ):
        edges.extend([(arm, linker), (linker, target)])
    return make_graph([6] * 11 + [9, 17], edges)


def diether(g):
    elements = [6] * 5 + [9, 17]
    edges = [(W, U), (W, V), (W, 5), (W, 6)]
    for arm, z, target in ((U, 8, A), (V, 6, A), (U, 6, B), (V, 8, B)):
        last = arm
        for element in (z, *([6] * g)):
            atom = len(elements)
            elements.append(element)
            edges.append((last, atom))
            last = atom
        edges.append((last, target))
    return make_graph(elements, edges)


def isotope_paths(mol, arm, target):
    """Enumerate real target occurrences by sphere and first atom after the arm."""
    counts = Counter()
    stack = [(W, arm)]
    while stack:
        path = stack.pop()
        if path[-1] == target:
            counts[len(path) - 1, path[2]] += 1
            continue
        for atom in mol.GetAtomWithIdx(path[-1]).GetNeighbors():
            if atom.GetIdx() not in path:
                stack.append((*path, atom.GetIdx()))
    return counts


def prefix(mol):
    _, z, adj, extra = _graph(mol)
    labels, marks, edges, tops, _, height = _dag(
        z, adj, _blocks(adj), extra, W, (U, V), 10000
    )
    assert _compare(labels, marks, edges, tops, height) == (None, 0, None)
    return labels, marks, edges, tops, height


def check_cage_paths(mol):
    labels, marks, edges, tops, height = prefix(mol)
    for arm, top in zip((U, V), tops, strict=True):
        # The two parallel methylenes encounter a terminal ring return at
        # their fourth local sphere. Its missing children decide sphere five.
        paired1, paired2, single = edges[top]
        for paired in (paired1, paired2):
            assert _compare(labels, marks, edges, (single, paired), height) == ("1a", 1, 5)
        for target in (A, B):
            counts = isotope_paths(mol, arm, target)
            first = min(depth for depth, _ in counts)
            assert first == 3
            # Read sphere three in constitutional priority order. The two
            # constitutionally tied parallel methylenes give identical masses.
            neighbors = [a.GetIdx() for a in mol.GetAtomWithIdx(arm).GetNeighbors()
                         if a.GetIdx() != W]
            masses = [12 + counts[first, p] for p in reversed(neighbors)]
            paired_target = (arm, target) in ((U, A), (V, B))
            assert masses == ([12, 13, 13] if paired_target else [13, 12, 12])


def check_diether_paths(mol, g):
    prefix(mol)
    for target in (A, B):
        for arm in (U, V):
            counts = isotope_paths(mol, arm, target)
            totals = Counter()
            for (depth, linker), n in counts.items():
                totals[depth] += n
                if depth == g + 3:
                    # The oxygen parent precedes carbon already under Rule 1a.
                    oxygen_first = (arm, target) in ((U, A), (V, B))
                    assert mol.GetAtomWithIdx(linker).GetAtomicNum() == (8 if oxygen_first else 6)
            assert totals == {g + 3: 1, 3 * g + 7: 1}


def check_descriptors(mol, cw_a):
    rng = Random(1357)
    opposite = {"R": "S", "S": "R"}
    for labels in ((), (A,), (B,), (A, B)):
        for tag in (CW, CCW):
            expected = None
            if len(labels) == 1:
                expected = cw_a if (labels == (A,)) == (tag == CW) else opposite[cw_a]
            configured = Chem.Mol(mol)
            for atom in labels:
                configured.GetAtomWithIdx(atom).SetIsotope(13)
            configured.GetAtomWithIdx(W).SetChiralTag(tag)
            order = list(range(mol.GetNumAtoms()))
            rng.shuffle(order)
            for structure, root in ((configured, W), (Chem.RenumberAtoms(configured, order), order.index(W))):
                rdCIPLabeler.AssignCIPLabels(structure)
                atom = structure.GetAtomWithIdx(root)
                actual = atom.GetProp("_CIPCode") if atom.HasProp("_CIPCode") else None
                assert actual == expected, (labels, tag, root, actual, expected)


def check_alkene(mol, senior_u_for_a):
    graph = Chem.RWMol(mol)
    partner = graph.AddAtom(Chem.Atom(6))
    fluorine, chlorine = (a.GetIdx() for a in mol.GetAtomWithIdx(W).GetNeighbors()
                          if a.GetAtomicNum() in (9, 17))
    for atom in (fluorine, chlorine):
        graph.RemoveBond(W, atom)
        graph.AddBond(partner, atom, Chem.BondType.SINGLE)
    graph.AddBond(W, partner, Chem.BondType.DOUBLE)
    Chem.SanitizeMol(graph)
    rng = Random(23617)
    for probe in (A, B):
        for cis in (True, False):
            m = Chem.Mol(graph)
            m.GetAtomWithIdx(probe).SetIsotope(13)
            bond = m.GetBondBetweenAtoms(W, partner)
            bond.SetStereoAtoms(U, chlorine)
            bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
            Chem.SetDoubleBondNeighborDirections(m)
            senior_u = senior_u_for_a == (probe == A)
            expected = "Z" if senior_u == cis else "E"
            order = list(range(m.GetNumAtoms()))
            rng.shuffle(order)
            parsed = Chem.MolFromSmiles(Chem.MolToSmiles(m))
            for structure in (m, Chem.RenumberAtoms(m, order), parsed):
                double, = [b for b in structure.GetBonds()
                           if b.GetBondType() == Chem.BondType.DOUBLE]
                if double.HasProp("_CIPCode"):
                    double.ClearProp("_CIPCode")
                rdCIPLabeler.AssignCIPLabels(structure)
                assert double.HasProp("_CIPCode") and double.GetProp("_CIPCode") == expected


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    mol = cage()
    check_cage_paths(mol)
    check_descriptors(mol, "R")
    check_alkene(mol, False)
    for g in (0, 1, 2, 4):
        mol = diether(g)
        check_diether_paths(mol, g)
        check_descriptors(mol, "S")
        check_alkene(mol, True)
    print("RDKit", rdBase.rdkitVersion, "passed 80 tetrahedral and 60 double-bond descriptor checks.")
    print("Cage: sphere 3; diether deciding spheres: 3, 4, 5, 7.")


if __name__ == "__main__":
    main()
