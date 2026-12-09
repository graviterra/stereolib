"""Certify an atom-correspondent, strand-passage-free path for the two Whitehead-model rings.

The interpolation is a deformation of the two polygons, not a reaction
trajectory. Only the central inter-ring bond and product carbonyl oxygens are
omitted. With no bond crossing, the original and resulting carbon links are
ambient isotopic regardless of how complete any chosen polynomial invariant is.
"""

from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

from alkene_link_mirror_path import read_sdf, separate_incident, separate_nonincident

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/alkene-link-types"


def carbon_coordinates(path):
    lines = path.read_text().splitlines()
    count = int(lines[0])
    if len(lines) != count + 2:
        raise ValueError("unexpected XYZ atom count")
    coords = []
    for i, line in enumerate(lines[2:]):
        symbol, x, y, z = line.split()
        if symbol != "C":
            continue
        if i != len(coords):
            raise ValueError("expected first 64 atoms to be the ring carbons")
        coords.append(tuple(map(Fraction, (x, y, z))))
    assert len(coords) == 64
    return coords


def cycle_edges(cycles):
    return {
        tuple(sorted((a, b)))
        for cycle in cycles
        for a, b in zip(cycle, cycle[1:] + cycle[:1], strict=True)
    }


def verify(start, finish, bonds):
    count = 0
    for e, f in combinations(sorted(bonds), 2):
        common = set(e) & set(f)
        if common:
            (h,) = common
            rest_e, rest_f = (next(i for i in edge if i != h) for edge in (e, f))
            ids = (h, rest_e, rest_f)
            test = separate_incident
        else:
            ids = e + f
            test = separate_nonincident
        if not test([start[i] for i in ids], [finish[i] for i in ids]):
            raise ValueError(f"no full-interval separation certificate for {e} and {f}")
        count += 1
    return count


def verify_parent(parent):
    bases = [DATA / s for s in (parent, "whitehead-ketones-32")]
    sdfs = [read_sdf(base.with_suffix(".sdf")) for base in bases]
    left, right = sdfs[0][2]
    assert len(left) == len(right) == 32
    bonds = cycle_edges(sdfs[0][2])
    assert len(bonds) == 64 and bonds == cycle_edges(sdfs[1][2])
    assert {left[0], right[0]} == {ring[0] for ring in sdfs[1][2]}
    exact = [carbon_coordinates(base.with_suffix(".xyz")) for base in bases]
    for sdf, coords in zip(sdfs, exact, strict=True):
        for i, point in enumerate(coords):
            assert all(
                abs(Fraction(v, 10000) - w) <= Fraction(1, 20000)
                for v, w in zip(sdf[0][i], point, strict=True)
            )
    # Clear all denominators without rounding any Cartesian coordinate.
    den = lcm(*(v.denominator for row in exact for pt in row for v in pt))
    integer = [[tuple(int(v * den) for v in pt) for pt in row] for row in exact]
    assert verify(*integer, bonds) == 2016
    assert verify(sdfs[0][0][:64], sdfs[1][0][:64], bonds) == 2016
    print(
        f"{parent} to two ketones: 2,016 full-interval bond pairs on XYZ, repeated on SDF."
    )


def main():
    for parent in ("whitehead-32", "whitehead-min-32", "whitehead-second-32"):
        verify_parent(parent)


if __name__ == "__main__":
    main()
