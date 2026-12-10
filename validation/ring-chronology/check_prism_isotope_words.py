"""Enumerate all isotope patterns against independently generated prism automorphisms."""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

from rdkit import Chem

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from prism_isotope_sites import expected_strict_sites, prism_isotope_sites


def cage_group(n):
    graph = Chem.RWMol()
    for _ in range(2 * n):
        graph.AddAtom(Chem.Atom(6))
    for j in range(n):
        for a, b in ((j, (j + 1) % n), (j + n, (j + 1) % n + n), (j, j + n)):
            graph.AddBond(a, b, Chem.BondType.SINGLE)
    mol = graph.GetMol()
    Chem.SanitizeMol(mol)
    neighbors = tuple(tuple(atom.GetIdx() for atom in v.GetNeighbors()) for v in mol.GetAtoms())
    return neighbors, mol.GetSubstructMatches(mol, uniquify=False, maxMatches=1000)


def preserved_masks(perm):
    """A preserved isotope subset is exactly a union of permutation cycles."""
    seen = set()
    masks = [0]
    for start in range(len(perm)):
        if start in seen:
            continue
        cycle = 0
        i = start
        while i not in seen:
            seen.add(i)
            cycle |= 1 << i
            i = perm[i]
        masks += [m | cycle for m in masks]
    return masks


def check_all_patterns(n):
    neighbors, group = cage_group(n)
    assert len(group) == 4 * n
    count = 1 << (2 * n)
    # Generate the uncoloured group once. Use it directly to ask whether any
    # symmetry fixing a site interchanges any of its three carbon neighbours.
    tied_vertices = [0] * count
    periods = [n] * count
    reflections = [0] * count
    for perm in group:
        moving = sum(1 << v for v, row in enumerate(neighbors)
                     if perm[v] == v and any(perm[w] != w for w in row))
        offset = perm[0]
        reverses = offset < n and perm[1] == (offset - 1) % n
        rotation = offset < n and perm[1] == (offset + 1) % n
        for mask in preserved_masks(perm):
            tied_vertices[mask] |= moving
            if reverses:
                reflections[mask] |= 1 << offset
            if rotation and offset:
                periods[mask] = min(periods[mask], offset)

    by_weight = [0] * (2 * n + 1)
    words = list(product((0, 1), repeat=n))
    for top in words:
        for bottom in words:
            mask = sum(bit << i for i, bit in enumerate((*top, *bottom)))
            sites = prism_isotope_sites(top, bottom)
            tied = sum(1 << j for j in sites.tied_columns)
            assert tied_vertices[mask] == tied | (tied << n), (n, mask, sites)
            assert periods[mask] == sites.period
            axes = sum(1 << a for a in range(n) if a % sites.period == sites.reflection_residue)
            assert reflections[mask] == axes
            assert sites.strict_columns == tuple(j for j in range(n) if not (tied >> j) & 1)
            by_weight[mask.bit_count()] += 2 * n - tied_vertices[mask].bit_count()

    for q in map(Fraction, (0, 1, "1/2", "1/3", "3/4")):
        observed = sum(total * q**k * (1 - q)**(2*n - k) for k, total in enumerate(by_weight))
        assert expected_strict_sites(n, q) == observed, (n, q)
    return count


def check_two_marks(n):
    empty = (0,) * n
    one = (1, *empty[1:])
    displaced = (0, 1, *empty[2:])
    assert prism_isotope_sites(empty, empty).strict_sites == 0
    # The stabilizing vertical mirror of one mark fixes its own column.
    assert 0 in prism_isotope_sites(one, empty).tied_columns
    # A common reflection would require its offset to be both 0 and 2 modulo n.
    two = prism_isotope_sites(one, displaced)
    assert two.reflection_residue is None and two.strict_sites == 2 * n
    assert prism_isotope_sites("1" + "0" * (n - 1), "01" + "0" * (n - 2)) == two
    if n % 2 == 0:
        # The vertical plane bisecting the two adjacent same-layer marks
        # gives a reflection i -> 1-i, proving achirality of the regular cage.
        # For even n that plane contains no vertex.
        adjacent = prism_isotope_sites((1, 1, *empty[2:]), empty)
        assert (adjacent.period, adjacent.reflection_residue, adjacent.strict_sites) == (n, 1, 2*n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert len(cage_group(4)[1]) == 48
    try:
        prism_isotope_sites([0] * 4, [0] * 4)
    except ValueError:
        pass
    else:
        raise AssertionError("The cube permits additional rung/rail exchanges")
    sizes = (3, 5, 6, 7, 8)
    patterns = sum(check_all_patterns(n) for n in sizes)
    for n in range(3, 101):
        if n != 4:
            check_two_marks(n)
    print(f"All {patterns} isotope patterns for prism sizes {sizes} agree with the "
          "graph automorphisms, reflection cosets and exact expectations. "
          "Two-mark controls pass through n=100.")
