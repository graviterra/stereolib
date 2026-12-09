"""Check the connected 64-site Whitehead counterexample from its archived V2000 file.

Requires NumPy and RDKit through the project diagram reader. Run from any directory
with ordinary Python (assertions enabled). No geometry optimization or network.
"""

import sys
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_ring_linking import edges, embedded, sub
from ring_link_diagram import canonical, conway, exact_diagram, references

SDF = ROOT / "docs/papers/data/alkene-link-types/whitehead-min-32.sdf"
SCALE = 10_000  # Coordinate grid per angstrom.


def grid_coordinate(field):
    value = SCALE * Fraction(field.strip())
    assert value.denominator == 1, "coordinate is off the deposited grid"
    return value.numerator


def main():
    lines = SDF.read_text().splitlines()
    counts = lines[3]
    assert "V2000" in counts
    n, m = int(counts[:3]), int(counts[3:6])
    atoms = lines[4 : 4 + n]
    bond_rows = lines[4 + n : 4 + n + m]
    assert [row[31:34].strip() for row in atoms] == ["C"] * 64 + ["H"] * 124
    xyz = [
        tuple(grid_coordinate(row[j : j + 10]) for j in (0, 10, 20))
        for row in atoms[:64]
    ]
    heavy_edges = []
    for row in bond_rows:
        i, j = int(row[:3]) - 1, int(row[3:6]) - 1
        if max(i, j) < 64:
            heavy_edges.append(tuple(sorted((i, j))))
    cycles = (tuple(range(32)), tuple(range(32, 64)))
    bridge = (0, 48)
    expected = [tuple(sorted(e)) for cycle in cycles for e in edges(cycle)] + [bridge]
    assert sorted(heavy_edges) == sorted(expected) and len(set(heavy_edges)) == 65
    # All positions are on the same integer grid. No coordinate passes through a float.
    moved = [
        (x + (100 * SCALE if i >= 32 else 0), y, z) for i, (x, y, z) in enumerate(xyz)
    ]
    for endpoint in (xyz, moved):
        assert len(set(endpoint)) == 64
        embedded(endpoint, heavy_edges)
    for cycle in cycles:
        for i, j in combinations(cycle, 2):
            assert sub(xyz[i], xyz[j]) == sub(moved[i], moved[j])
    assert max(moved[i][0] for i in cycles[0]) == 52_172
    assert min(moved[i][0] for i in cycles[1]) == 956_144
    diagram = exact_diagram(xyz, cycles, (1, 0, 1))
    assert references()[canonical(diagram)] == "Whitehead"
    poly = conway(diagram)
    assert len(poly) == 4 and poly[:3] == (0, 0, 0) and abs(poly[3]) == 1
    # On a two-component link the linear Conway coefficient is the linking number.
    # A split link has zero polynomial; the separating x plane proves splitness directly.
    assert conway(exact_diagram(moved, cycles, (1, 0, 1))) == (0,)
    print(
        f"{comb(len(heavy_edges), 2):,} bond-pair checks at each endpoint; all cycle vectors identical."
    )
    print(
        f"Whitehead Conway coefficients {poly}; translated link split by x = 50 angstroms."
    )


if __name__ == "__main__":
    main()
