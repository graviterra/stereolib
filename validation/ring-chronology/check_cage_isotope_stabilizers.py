"""Replay the truncated-tetrahedron census, physical port orders, and a local kernel."""
from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path
import sys

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from cage_isotope_stabilizers import placement_census, truncated_tetrahedron
from check_cage_isotope_activation import cage
from fresh_isotope_priority import compare_carriers


def geometry():
    corners = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    points = [tuple(2*x + y for x, y in zip(corners[i], corners[j]))
              for i, j in permutations(range(4), 2)]
    # One third of an original edge is one unit in this scaled truncation.
    edges = [(v, w) for v, w in combinations(range(12), 2)
             if sum((x-y)**2 for x, y in zip(points[v], points[w])) == 8]
    return cage(points, edges)


def by_enumeration(graph, group, improper):
    """Independent 4096-placement control, using RDKit's full uncoloured graph action."""
    counts = Counter()
    for k in range(13):
        for marks in combinations(range(12), k):
            chosen = set(marks)
            stab = [p for p in group if all(p[v] in chosen for v in chosen)]
            strict = 0
            for atom in graph.GetAtoms():
                v = atom.GetIdx()
                rooted = [p for p in stab if p[v] == v]
                classes = {frozenset(p[a.GetIdx()] for p in rooted) for a in atom.GetNeighbors()}
                strict += len(classes) == 3
            counts[k, strict, any(p in improper for p in stab)] += 1
    return counts


def all_strict_formula():
    # The transpositions that preserve a colouring generate a Young subgroup:
    # corner labels interchangeable by transpositions form equivalence classes.
    # For each set partition, constancy on its subgroup orbits contributes
    # product(1+x^orbit-size). The five partition shapes have respective
    # summed Mobius coefficients 1,-6,3,8,-6 (individual coefficient
    # product over blocks of (-1)^(size-1) (size-1)!).
    coeff = [comb(12, k) for k in range(13)]
    for a in range(3):
        for b in range(6):
            coeff[a + 2*b] -= 6 * comb(2, a) * comb(5, b)
    for a in range(3):
        for b in range(3):
            coeff[2*a + 4*b] += 3 * comb(2, a) * comb(2, b)
    for a in range(3):
        for b in range(2):
            coeff[3*a + 6*b] += 8 * comb(2, a)
    coeff[0] -= 6
    coeff[12] -= 6
    return coeff


def physical_orders(framed, marks, stabilizer):
    mol = Chem.Mol(framed)
    for v in marks:
        mol.GetAtomWithIdx(v).SetIsotope(13)
    labels = []
    for v in range(12):
        atom = mol.GetAtomWithIdx(v)
        ports = [a.GetIdx() for a in atom.GetNeighbors()]
        rooted = [p for p in stabilizer if p[v] == v]
        wins = dict.fromkeys(ports, 0)
        strict = True
        for a, b in combinations(ports, 2):
            order = compare_carriers(mol, v, (a, b), zero_duplicate_mass=True)
            tie = a < 12 and b < 12 and any(p[a] == b for p in rooted)
            assert (order.sign == 0) == tie, (marks, v, a, b, order)
            if order.sign:
                wins[a if order.sign > 0 else b] += 1
            strict &= not tie
        if strict:
            assert set(wins.values()) == set(range(4))
            priority = sorted(range(4), key=lambda i: wins[ports[i]], reverse=True)
            odd = sum(a > b for a, b in combinations(priority, 2)) % 2
            cw = atom.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW
            assert atom.GetChiralTag() in (Chem.ChiralType.CHI_TETRAHEDRAL_CCW,
                                          Chem.ChiralType.CHI_TETRAHEDRAL_CW)
            letter = "R" if cw != odd else "S"
            rdCIPLabeler.AssignCIPLabels(mol, atomsToLabel=[v], maxRecursiveIterations=5_000_000)
            assert atom.GetProp("_CIPCode") == letter, (marks, v, letter)
            labels.append(letter)
        else:
            labels.append("-")
    return "".join(labels)


def local_kernel():
    # Split edge 0--1 in each copy of K4 by vertex 4, then join the
    # subdivision vertices of the copies. Every carbon has three C neighbours.
    rw = Chem.RWMol()
    for _ in range(10):
        rw.AddAtom(Chem.Atom(6))
    half = [e for e in combinations(range(4), 2) if e != (0, 1)] + [(0, 4), (1, 4)]
    for offset in (0, 5):
        for a, b in half:
            rw.AddBond(a+offset, b+offset, Chem.BondType.SINGLE)
    rw.AddBond(4, 9, Chem.BondType.SINGLE)
    m = rw.GetMol()
    Chem.SanitizeMol(m)
    group = m.GetSubstructMatches(m, uniquify=False, maxMatches=33)
    assert len(group) == 32
    neighbors = [tuple(a.GetIdx() for a in v.GetNeighbors()) for v in m.GetAtoms()]
    census = placement_census(neighbors, group)
    m.GetAtomWithIdx(0).SetIsotope(13)
    rooted = [p for p in group if p[0] == 0 and p[2] == 2]
    assert len(rooted) == 4 and all(p[w] == w for p in rooted for w in neighbors[2])
    for ports in combinations(neighbors[2], 2):
        assert compare_carriers(m, 2, ports, zero_duplicate_mass=True).sign
    assert census[1, 10, None] == 0


def main():
    neighbors, group, improper = truncated_tetrahedron()
    graph, framed = geometry()
    maps = graph.GetSubstructMatches(graph, uniquify=False, maxMatches=25)
    assert len(maps) == 24 and set(maps) == set(group)
    counts = placement_census(neighbors, group, improper)
    assert counts == by_enumeration(graph, maps, improper)
    assert counts == placement_census(neighbors, reversed(group), iter(improper))
    assert all_strict_formula() == [counts[k, 12, False] + counts[k, 12, True] for k in range(13)]
    assert [counts[k, 12, True] for k in range(13)] == [0]*4 + [6] + [0]*3 + [6] + [0]*4
    assert counts[2, 12, False] == 36 and sum(all_strict_formula()) == 3428
    words = {}
    for marks, strict, achiral in [
            ((), 0, True), ((0,), 10, True), ((0, 4), 12, False), ((0, 8), 12, False),
            ((0, 4, 8, 9), 12, True), ((0, 2, 4, 8), 12, False), ((1, 5, 6, 10), 8, True)]:
        stab = [p for p in maps if {p[v] for v in marks} == set(marks)]
        assert any(p in improper for p in stab) == achiral
        word = physical_orders(framed, marks, stab)
        words[marks] = word
        assert word.count("R") + word.count("S") == strict
        if achiral:
            assert word.count("R") == word.count("S")
        print(f"carbon-13 sites {marks}: {strict} strict, indexed descriptors {word}")
    # Shift one mark between adjacent ends of an inter-triangle bond. This
    # destroys the sole class of improper cage symmetries, yet preserves every
    # indexed full CIP descriptor, at identical geometry and isotope formula.
    assert 2 in neighbors[9]
    assert words[(0, 2, 4, 8)] == words[(0, 4, 8, 9)] == "SSRSRRSRSRRS"
    local_kernel()
    print("4096 indexed colourings, closed-form coefficients and the remote symmetry check agree.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
