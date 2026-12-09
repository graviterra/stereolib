"""Name straight-bond motion components of freely jointed decorated unicyclic graphs.

Atom/bond colours and optional static ordered relations follow single_ring_name.
A list of tetrahedral_centers requests continuous preservation of the selected
explicit four-ligand tetrahedra. Other colours/relations constrain only atom
correspondence. Bond lengths, angles and alkene planarity are unrestricted. Coordinates may be integers, Fractions or exact rational strings.
"""

import argparse
import json
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import lcm
from operator import index
from pathlib import Path

from alkene_ring_linking import cross, dot, embedded, sub
from heptagon_motion_class import oriented_heptagon_xi
from rdkit import Chem
from single_ring_name import (
    chemically_rooted,
    constitution,
    diagram,
    from_events,
    sdf_record,
)


def _det(a, b, c):
    return dot(cross(a, b), c)


def _sgn(v):
    return (v > 0) - (v < 0)


def hexagon_class(points):
    """Return Calvo's (ambient knot, curl) for an already validated ordered hexagon."""
    if len(points) != 6:
        raise ValueError("expected six ordered vertices")
    delta = [(i, i * i, i**3) for i in range(6)]

    @cache
    def orient(a, b, c, d):
        base = [sub(points[i], points[a]) for i in (b, c, d)]
        initial = _det(*base)
        if initial:
            return _sgn(initial)
        # Signs at positive infinitesimal t in p_i+t*(i,i²,i³). The cubic
        # coefficient is a nonzero Vandermonde determinant for distinct IDs.
        change = [sub(delta[i], delta[a]) for i in (b, c, d)]
        coeff = [0] * 4
        for mask in product((0, 1), repeat=3):
            coeff[sum(mask)] += _det(
                *[(change if k else base)[i] for i, k in enumerate(mask)]
            )
        return next(_sgn(c) for c in coeff if c)

    intersections = []
    for i in (0, 2, 4):
        a, b, c, d, e, f = ((i + j) % 6 for j in range(6))
        intersection = 0
        for u, v in ((d, e), (e, f)):
            # Interior intersection with the oriented triangle abc.
            side = orient(a, b, c, v)
            if (
                side != orient(a, b, c, u)
                and len({orient(u, v, k, l) for k, l in ((a, b), (b, c), (c, a))}) == 1
            ):
                intersection += side
        intersections.append(intersection)
    if 0 in intersections:
        return "unknot", 0
    if intersections not in ([1, 1, 1], [-1, -1, -1]):
        raise AssertionError("invalid triangle piercing numbers on an embedded hexagon")
    # A true trefoil cannot have zero curl even at the unperturbed coordinates.
    curl = _sgn(_det(*(sub(points[i], points[0]) for i in (2, 4, 1))))
    assert curl != 0
    return ("right-trefoil" if intersections[0] == 1 else "left-trefoil"), curl


def small_knot(points):
    """Complete Jones lookup on the proven list of ambient knots with at most seven sticks."""
    import regina

    k = from_events(diagram(points, list(range(len(points)))))
    jones = k.jones()
    possibilities = (
        ("unknot", regina.ExampleLink.unknot),
        ("right-trefoil", regina.ExampleLink.trefoilRight),
        ("left-trefoil", regina.ExampleLink.trefoilLeft),
        ("figure-eight", regina.ExampleLink.figureEight),
    )
    names = [n for n, link in possibilities if link().jones() == jones]
    if len(names) != 1:
        raise ValueError("diagram polynomial outside the short-polygon catalogue")
    return names[0]


TETRAHEDRAL_RELATION = "$short-ring-motion/positive-ligand-order"


def tetrahedral_relations(xyz, bonds, centers):
    """Encode the measured parity without assigning chemical priorities.

    Record all 12 positive orderings of the four bond ends, anchored at their
    centre. Coordinate signs are read only for explicitly requested atoms.
    """
    centers = tuple(map(index, centers))
    if len(set(centers)) != len(centers) or any(
        h < 0 or h >= len(xyz) for h in centers
    ):
        raise ValueError("tetrahedral_centers must contain distinct valid atom indices")
    adj = [set() for _ in xyz]
    for i, j, _ in bonds:
        adj[i].add(j)
        adj[j].add(i)

    def volume(ids):
        a, b, c, d = (xyz[i] for i in ids)
        return _det(sub(a, d), sub(b, d), sub(c, d))

    out = []
    for h in centers:
        ns = tuple(sorted(adj[h]))
        if len(ns) != 4:
            raise ValueError(
                "a specified tetrahedral centre must have four explicit neighbours"
            )
        vol = volume(ns)
        if not vol or any(
            vol * volume(ns[:i] + (h,) + ns[i + 1 :]) <= 0 for i in range(4)
        ):
            raise ValueError(
                "specified centre must lie strictly inside a nondegenerate ligand tetrahedron"
            )
        out.extend(
            (TETRAHEDRAL_RELATION, (h, *p)) for p in permutations(ns) if volume(p) > 0
        )
    assert len(out) == 12 * len(centers)
    return out


def name(record):
    vertex = list(record["vertex"])
    bonds = list(record["bonds"])
    relations = list(record.get("relations", ()))

    def rational(x):
        return Fraction(x) if isinstance(x, (str, Fraction)) else Fraction(index(x))

    coords = [tuple(map(rational, p)) for p in record["xyz"]]
    denom = lcm(*(x.denominator for p in coords for x in p))
    xyz = [tuple(int(x * denom) for x in p) for p in coords]
    if len(xyz) != len(vertex) or any(len(p) != 3 for p in xyz):
        raise ValueError("expected one exact 3-vector per atom")
    ring = constitution(vertex, bonds)
    if any(label == TETRAHEDRAL_RELATION for label, _ in relations):
        raise ValueError("reserved tetrahedral relation name")
    relations.extend(
        tetrahedral_relations(xyz, bonds, record.get("tetrahedral_centers", ()))
    )
    n = len(ring)
    if not 3 <= n <= 7:
        raise ValueError("supported cycle length is 3 through 7")
    embedded(xyz, [(i, j) for i, j, _ in bonds])
    points = [xyz[i] for i in ring]
    ambient, sign = hexagon_class(points) if n == 6 else ("unknot", 0)
    if n == 7:
        ambient = small_knot(points)
        sign = oriented_heptagon_xi(points) if ambient == "figure-eight" else 0
    candidates = []
    for a, i in enumerate(ring):
        for d in (1, -1):
            key = chemically_rooted(vertex, bonds, relations, i, ring[(a + d) % n])
            # Calvo's cyclic shift and reversal fixing vertex 0 both negate curl.
            # Seven-stick figure-eight Xi changes only with reversal.
            component = sign * d * (-1 if n == 6 and a % 2 else 1)
            candidates.append((key, component))
    key, component = min(candidates)
    return {
        "schema": "short-ring-motion-1",
        "rooted_incidence": key,
        "ambient_knot": ambient,
        "component": component,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input",
        type=Path,
        help="JSON graph, or an SDF yielding integer coordinates on a 10⁻⁶ Å grid",
    )
    args = parser.parse_args()
    record = (
        json.loads(args.input.read_text())
        if args.input.suffix == ".json"
        else sdf_record(Chem.SDMolSupplier(str(args.input), removeHs=False)[0])
    )
    print(json.dumps(name(record), separators=(",", ":")))
