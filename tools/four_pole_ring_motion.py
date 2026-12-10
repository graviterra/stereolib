"""Straight-edge K4,n with n labelled apices strictly inside their common base tetrahedron.

JSON input contains "base" (four ordered Cartesian points) and "apices" (one or
more ordered points). Use integers or strings for exact rational coordinates.
No persistent constraint is placed on any base atom's own ligand environment.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from operator import index
from pathlib import Path


def point(row):
    if len(row) != 3:
        raise ValueError("expected three coordinates")
    return tuple(
        Fraction(x) if isinstance(x, (str, Fraction)) else Fraction(index(x))
        for x in row
    )


def dif(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def det(a, b, c):
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def weights(base, apices):
    """Return the labelled base orientation and all positive barycentric rows."""
    if len(base) != 4 or not apices:
        raise ValueError("four base sites and at least one strict apex required")
    o, p, q, r = map(point, base)
    e, f, g = (dif(v, o) for v in (p, q, r))
    volume = det(e, f, g)
    if not volume:
        raise ValueError("coplanar base tetrahedron")
    rows = []
    for v in map(point, apices):
        d = dif(v, o)
        x, y, z = det(d, f, g) / volume, det(e, d, g) / volume, det(e, f, d) / volume
        bary = (1 - x - y - z, x, y, z)
        if min(bary) <= 0:
            raise ValueError("apex is not strictly inside the ligand tetrahedron")
        rows.append(bary)
    return (1 if volume > 0 else -1), tuple(rows)


def low_pair(a, b):
    """The labels of the two smallest b/a ratios; a middle tie blocks embedding."""
    if len(a) != 4 or len(b) != 4 or min(*a, *b) <= 0:
        raise ValueError("expected two positive four-coordinate rows")
    # Homogeneous rows need not sum to one. Fraction avoids float division for integers.
    ratios = tuple(Fraction(y) / Fraction(x) for x, y in zip(a, b, strict=True))
    order = sorted(range(4), key=ratios.__getitem__)
    if ratios[order[1]] == ratios[order[2]]:
        raise ValueError("two straight spokes intersect or overlap")
    return tuple(sorted(order[:2]))


def component(base, apices):
    """Exact complete invariant for fixed vertex identities."""
    hand, rows = weights(base, apices)
    return hand, tuple(low_pair(a, b) for a, b in combinations(rows, 2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    rec = json.loads(parser.parse_args().record.read_text())
    print(json.dumps(component(rec["base"], rec["apices"])))
