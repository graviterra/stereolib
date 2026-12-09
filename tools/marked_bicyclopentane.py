"""Exact straight-bond motion classes of a K2,3 core with both bridgeheads strict.

Core order is two hubs followed by three bridges. All coordinates are exact.
Graph names also support the pendant trees and strict tetrahedra of the
two-core reduction. This reader imposes no bond lengths or energy conditions.
"""

import argparse
from fractions import Fraction
from itertools import permutations
import json
from operator import index
from pathlib import Path

from alkene_ring_linking import cross, dot, sub
from tetrahedral_ring_core import residual_motion

FRAME = "$marked-bicyclopentane/ordered-bridges"


def _sign(x):
    return (x > 0) - (x < 0)


def _point(row):
    if len(row) != 3:
        raise ValueError("expected a 3-vector")
    return tuple(
        Fraction(v) if isinstance(v, (str, Fraction)) else Fraction(index(v))
        for v in row
    )


def _det(a, b, c):
    return dot(a, cross(b, c))


def affine_coordinates(points):
    """Return signed hub determinant at A and B's affine coordinates (h,b1,b2,b3)."""
    a, b, *us = map(_point, points)
    if len(us) != 3:
        raise ValueError("expected two hubs and three bridges")
    rays = tuple(sub(u, a) for u in us)
    delta = _det(*rays)
    if not delta:
        raise ValueError("first bridgehead fails the strict determinant condition")
    v = sub(b, a)
    bs = tuple(_det(*(rays[:i] + (v,) + rays[i + 1 :])) / delta for i in range(3))
    return _sign(delta), (1 - sum(bs), *bs)


def component(points):
    """Return both local signs and the additional affine sign for a labelled core."""
    sign, (h, *bs) = affine_coordinates(points)
    if not h:
        raise ValueError("second bridgehead fails the strict determinant condition")
    if h < 0:
        return sign, -sign, 0
    middle = _sign(sorted(bs)[1])
    if not middle:
        raise ValueError("two straight spokes intersect or overlap")
    return sign, sign, middle


def name(record):
    """Classify a full molecular record up to one admissible atom correspondence."""
    from short_ring_motion_name import TETRAHEDRAL_RELATION, tetrahedral_relations
    from single_ring_name import chemically_rooted

    reduced = residual_motion(record)
    adj = {i: set() for i in reduced["core_vertices"]}
    for i, j in reduced["core_edges"]:
        adj[i].add(j)
        adj[j].add(i)
    hubs = sorted(i for i in adj if len(adj[i]) == 3)
    us = sorted(i for i in adj if len(adj[i]) == 2)
    if (
        len(adj) != 5
        or len(hubs) != 2
        or len(us) != 3
        or any(adj[h] != set(us) for h in hubs)
    ):
        raise ValueError("expected a K2,3 core")
    centers = record.get("tetrahedral_centers", [])
    if not set(hubs) <= set(centers):
        raise ValueError("both bridgeheads must be designated strict tetrahedra")
    vertex, bonds = record["vertex"], record["bonds"]
    relations = list(record.get("relations", []))
    if any(label in (FRAME, TETRAHEDRAL_RELATION) for label, _ in relations):
        raise ValueError("reserved geometric relation name")
    xyz = list(map(_point, record["xyz"]))
    relations.extend(tetrahedral_relations(xyz, bonds, centers))
    candidates = []
    for a, b in permutations(hubs):
        for row in permutations(us):
            key = chemically_rooted(vertex, bonds, relations + [(FRAME, row)], a, b)
            signature = component([xyz[i] for i in (a, b, *row)])
            candidates.append((key, signature))
    graph, signature = min(candidates)
    return {
        "schema": "marked-bicyclopentane-1",
        "rooted_incidence": graph,
        "component": signature,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    print(json.dumps(name(json.loads(parser.parse_args().record.read_text()))))
