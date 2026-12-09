"""Classify unmarked straight-edge embeddings on six fixed labelled vertices by subgraphs.

Coordinates must be rational. Edge lengths and angles can change. Readings
are indexed by subgraph, root and orientation. Compare only under one fixed
vertex correspondence. No continuously marked tetrahedral frames are supported.
"""

import argparse
from fractions import Fraction
from itertools import combinations, count, pairwise, permutations, product
import json
from operator import index
from pathlib import Path

from alkene_ring_linking import dot, cross, sub, embedded
from short_ring_motion_name import hexagon_class

V = tuple(range(6))


def circuit_edges(c):
    return frozenset(tuple(sorted((i, j))) for i, j in pairwise((*c, c[0])))


def features():
    for omit in V:
        q = tuple(i for i in V if i != omit)
        yield "K5", frozenset(combinations(q, 2)), (omit, *q)
    for a in combinations(V, 3):
        if a[0] != 0:
            continue
        b = tuple(i for i in V if i not in a)
        # Single-reading routine orients 045 and 123.
        yield "link", circuit_edges(a) | circuit_edges(b), (a[0], *b, a[1], a[2])
    for a in combinations(V, 3):
        if a[0] != 0:
            continue
        b = tuple(i for i in V if i not in a)
        yield "simon", frozenset(tuple(sorted((i, j))) for i in a for j in b), a + b
    for bead in V:
        base = tuple(v for v in V if v != bead)
        for a, b in combinations(base, 2):
            es = set(combinations(base, 2))
            es.remove((a, b))
            es.update(tuple(sorted((u, bead))) for u in (a, b))
            yield (
                "sub5",
                frozenset(es),
                (bead, a, b, *(u for u in base if u not in (a, b))),
            )
    for tail in permutations(V[1:]):
        if tail[0] < tail[-1]:
            c = (0, *tail)
            yield "cycle", circuit_edges(c), c


def simon(xyz, first_view=0, mode="simon"):
    """Signed Simon invariant on uniform six-point coordinates, with a fixed ordering."""
    if mode not in ("simon", "K5", "sub5"):
        raise ValueError("unsupported Simon graph")

    def side(a, b, c):
        return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])

    # No projected three collinear. Triple edge crossings, if present, can be
    # split by a slight perturbation preserving every pair's signed crossing.
    for k in count(first_view):
        pts = [(x + k * z, y + k * k * z) for x, y, z in xyz]
        if all(side(*(pts[i] for i in tri)) for tri in combinations(V, 3)):
            break

    def crossing(a, b, c, d):
        u, v, w, z = (pts[i] for i in (a, b, c, d))
        if side(u, v, w) * side(u, v, z) > 0 or side(w, z, u) * side(w, z, v) > 0:
            return 0
        det = dot(cross(sub(xyz[b], xyz[a]), sub(xyz[d], xyz[c])), sub(xyz[a], xyz[c]))
        assert det
        return 1 if det > 0 else -1

    total = 0
    if mode == "simon":
        edges = [(i, j) for i in V[:3] for j in V[3:]]
        for (a, b), (c, d) in combinations(edges, 2):
            if a != c and b != d:
                w = (1 if (c - a) % 3 == 1 else -1) * (1 if (d - b) % 3 == 1 else -1)
                total += w * crossing(a, b, c, d)
    else:
        # Abstract disjointness is tested before subdividing the edge 1->2.
        for (a, b), (c, d) in combinations(combinations(V[1:], 2), 2):
            if len({a, b, c, d}) != 4:
                continue
            e = next(i for i in V[1:] if i not in (a, b, c, d))
            seq = (a, b, c, d, e)
            w = (-1) ** sum(u > v for u, v in combinations(seq, 2))

            def segments(i, j):
                return (
                    ((i, 0), (0, j))
                    if mode == "sub5" and (i, j) == (1, 2)
                    else ((i, j),)
                )

            total += w * sum(
                crossing(x, y, z, w)
                for x, y in segments(a, b)
                for z, w in segments(c, d)
            )
    return total


def triangle_link(p):
    """Intersection of oriented 123 with the oriented disk 045."""

    def orient(a, b, c, d):
        return dot(sub(p[b], p[a]), cross(sub(p[c], p[a]), sub(p[d], p[a])))

    total = 0
    for u, v in ((1, 2), (2, 3), (3, 1)):
        x, y = orient(0, 4, 5, u), orient(0, 4, 5, v)
        side = [orient(u, v, i, j) for i, j in ((0, 4), (4, 5), (5, 0))]
        if x * y < 0 and (min(side) > 0 or max(side) < 0):
            total += 1 if y > 0 else -1
    return total


def uniform(points, edges):
    """Move exactly to general position along an embedding-preserving affine segment."""

    def rational(x):
        return Fraction(x) if isinstance(x, (str, Fraction)) else Fraction(index(x))

    points = tuple(tuple(map(rational, row)) for row in points)
    if len(points) != 6 or any(len(p) != 3 for p in points) or len(set(points)) != 6:
        raise ValueError("expected six distinct labelled points in three dimensions")
    embedded(points, edges)
    for i, j in edges:
        for k in V:
            if k in (i, j):
                continue
            a, b = sub(points[i], points[k]), sub(points[j], points[k])
            if not any(cross(a, b)) and dot(a, b) < 0:
                raise ValueError("vertex on nonincident edge")
    u = [(i, i * i, i**3) for i in V]
    den = 1
    needs_perturbation = False
    for a, *rest in combinations(V, 4):
        uv = [(sub(points[i], points[a]), sub(u[i], u[a])) for i in rest]
        coeff = [0] * 4
        for bits in product((0, 1), repeat=3):
            x, y, z = (p[b] for p, b in zip(uv, bits, strict=True))
            coeff[sum(bits)] += dot(x, cross(y, z))
        assert coeff[3]
        needs_perturbation |= not coeff[0]
        q = next(i for i, x in enumerate(coeff) if x)
        den = max(den, 1 + sum(abs(x) for x in coeff[q + 1 :]) // abs(coeff[q]))
    if not needs_perturbation:
        return points
    return tuple(tuple(den * x + y for x, y in zip(p, v)) for p, v in zip(points, u))


def profile(points, edges):
    """Return occurrence-indexed numerical invariants for a fixed input numbering."""
    edgelist = [tuple(sorted(map(index, e))) for e in edges]
    if any(len(e) != 2 or not 0 <= e[0] < e[1] < 6 for e in edgelist) or len(
        set(edgelist)
    ) != len(edgelist):
        raise ValueError("expected distinct edges of a simple six-vertex graph")
    es = frozenset(edgelist)
    xyz = uniform(points, es)
    readings = []
    for kind, support, order in features():
        if support <= es:
            q = tuple(xyz[i] for i in order)
            val = (
                triangle_link(q)
                if kind == "link"
                else hexagon_class(q)
                if kind == "cycle"
                else simon(q, mode=kind)
            )
            readings.append((kind, order, val))
    return {
        "schema": "six-vertex-subgraph-profile-1",
        "edges": sorted(es),
        "readings": readings,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "record", type=Path, help="JSON with six xyz rows and zero-based edges"
    )
    record = json.loads(parser.parse_args().record.read_text())
    print(json.dumps(profile(record["xyz"], record["edges"]), separators=(",", ":")))
