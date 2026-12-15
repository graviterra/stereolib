#!/usr/bin/env python3
"""Exact free-torsion test for saturated carbon graphs covered by overlapping hexagons.

Input: {"n": n, "edges": [[0,1],...], "hands": [[atom,sign],...]}.
Hands are optional determinants of the first three carbon rays in increasing
neighbour order, sign +/-1. They are not CIP descriptors. Coordinates are in
units of 1/sqrt(3) pm. See cages-replay.md for the hypotheses and proof.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

Vec = tuple[Q, Q, Q]
Ring = tuple[int, ...]
Graph = tuple[set[int], ...]
Points = dict[int, Vec]
ZERO = (Q(0),) * 3
FRAME = tuple(
    tuple(map(Q, p)) for p in [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
)
FLOORS = {"CC": Q(154**2), "CH": Q(30361), "HH": Q(184**2)}


class Impossible(Exception):
    """A necessary condition failed inside the model."""


def add(*vs: Vec) -> Vec:
    return tuple(map(sum, zip(*vs, strict=True)))


def mul(k: Q | int, v: Vec) -> Vec:
    return tuple(k * x for x in v)


def sub(v: Vec, w: Vec) -> Vec:
    return add(v, mul(-1, w))


def dot(v: Vec, w: Vec) -> Q:
    return sum(x * y for x, y in zip(v, w, strict=True))


def cross(v: Vec, w: Vec) -> Vec:
    return tuple(v[i - 2] * w[i - 1] - v[i - 1] * w[i - 2] for i in range(3))


def graph(data: dict) -> tuple[Graph, dict[int, int]]:
    """Check a simple graph and its optional orientation constraints."""
    if not isinstance(data, dict) or set(data) - {"n", "edges", "hands"}:
        raise ValueError("Expected an object with n, edges and optional hands")
    n = data.get("n")
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive integer")
    adj = defaultdict(set)
    hands = {}
    for field in ("edges", "hands"):
        rows = data.get(field, [] if field == "hands" else None)
        if not isinstance(rows, list):
            raise TypeError(f"{field} must be a list")
        for row in rows:
            if (
                not isinstance(row, list)
                or len(row) != 2
                or any(type(k) is not int for k in row)
            ):
                raise ValueError(f"Expected integer pairs in {field}")
            i, j = row
            if not 0 <= i < n:
                raise ValueError(f"Bad index {i}")
            if field == "edges":
                if not 0 <= j < n or i == j or j in adj[i]:
                    raise ValueError(f"Bad or repeated edge {row}")
                adj[i].add(j)
                adj[j].add(i)
            else:
                if j not in (-1, 1) or i in hands or len(adj[i]) not in (3, 4):
                    raise ValueError(f"Bad hand {row}")
                hands[i] = j
    if len(adj) != n or any(not ns for ns in adj.values()):
        raise ValueError("Each vertex needs at least one bond")
    return tuple(adj[i] for i in range(n)), hands


def hexagons(g: Graph) -> list[Ring]:
    """All six-cycles, once each. Shorter cycles fail the curvature test."""
    rings = []

    def visit(path):
        start, last = path[0], path[-1]
        if len(path) >= 3 and start in g[last]:
            if len(path) < 6:
                raise Impossible(f"short cycle {path}")
            if path[1] < last:
                rings.append(path)
        if len(path) < 6:
            for v in sorted(g[last]):
                if v > start and v not in path:
                    visit((*path, v))

    for v in range(len(g)):
        visit((v,))
    return rings


def orient(r: Ring, x: int, a: int) -> Ring:
    i = r.index(x)
    step = 1 if r[(i + 1) % 6] == a else -1
    return tuple(r[(i + step * j) % 6] for j in range(6))


def overlaps(rings: list[Ring]):
    """Each directed link carries two rings ordered X,A,U,C,V,B."""
    adj = defaultdict(list)
    poles = {}
    for i, j in combinations(range(len(rings)), 2):
        r, s = rings[i], rings[j]
        shared = set(r) & set(s)
        if len(shared) < 3:
            continue
        # Girth >= 6 makes the common path induced and unique.
        inside = {
            u: {r[k - 1], r[(k + 1) % 6]} & shared
            for k, u in enumerate(r)
            if u in shared
        }
        mids = [u for u in shared if len(inside[u]) == 2]
        if not mids:  # e.g. two alternating triples
            continue
        if len(mids) == 1 and len(shared) == 3:
            x = mids[0]
            a = min(inside[x])
            length = 2
        elif len(mids) == 2 and len(shared) == 4:
            ends = tuple(sorted(shared - set(mids)))
            x = ends[0]
            a = next(iter(inside[x]))
            length = 3
            for k in (i, j):
                if poles.setdefault(k, ends) != ends:
                    raise Impossible(f"conflicting poles on {rings[k]}")
        else:
            raise Impossible("impossible common path")
        r, s = orient(r, x, a), orient(s, x, a)
        adj[i].append((j, length, r, s))
        adj[j].append((i, length, s, r))
    return adj, poles


def cover(rings, adj, n):
    seen = set()
    for i in sorted(adj):
        if i in seen:
            continue
        seen.add(i)
        q = deque([i])
        vertices = set(rings[i])
        order = []
        while q:
            u = q.popleft()
            for link in adj[u]:
                v = link[0]
                if v not in seen:
                    seen.add(v)
                    q.append(v)
                    order.append((u, *link))
                    vertices.update(rings[v])
        if len(vertices) == n and order:
            return order
    return None


def place(order, poles) -> Points:
    """Place a spanning tree of overlaps. Every unused constraint is tested later."""
    points = {}

    def put(k, labels, origin, a, b, c):
        x, _, _, z, _, _ = labels
        if k in poles and set(poles[k]) != {x, z}:
            raise Impossible(f"wrong poles on {labels}")
        distal = mul(Q(-5, 3), c) if k in poles else sub(add(a, b), c)
        offsets = (ZERO, a, sub(a, c), distal, sub(b, c), b)
        for v, offset in zip(labels, offsets, strict=True):
            pos = add(origin, offset)
            if points.setdefault(v, pos) != pos:
                raise Impossible(f"inconsistent position for {v}")

    for i, j, length, r, s in order:
        if not points:
            put(i, r, ZERO, *FRAME[:3])
        x, u, v, _, _, w = r
        origin = points[x]
        a, b, c = (
            sub(points[u], origin),
            sub(points[w], origin),
            sub(points[u], points[v]),
        )
        put(i, r, origin, a, b, c)
        d = mul(-1, add(a, b, c))
        if length == 2:
            put(j, s, origin, a, b, d)
        else:
            put(j, s, origin, a, d, c)
    return points


def measure(g: Graph, points: Points, *, bare: bool = False):
    """Check exact bonds and all valence angles. Complete hydrogen sites uniquely."""
    carbons = [mul(154, points[i]) for i in range(len(g))]
    hydrogens = []
    hands = {}
    for i, neighbours in enumerate(g):
        rays = [sub(points[j], points[i]) for j in sorted(neighbours)]
        if len(rays) == 2:
            a, b = rays
            missing = [
                mul(Q(1, 2), add(mul(-1, add(a, b)), mul(sign, cross(a, b))))
                for sign in (-1, 1)
            ]
        elif len(rays) in (3, 4):
            missing = [mul(-1, add(*rays))] if len(rays) == 3 else []
            hands[i] = 1 if dot(cross(*rays[:2]), rays[2]) > 0 else -1
        else:
            raise Impossible(f"invalid covered degree at {i}")
        all_rays = rays + missing
        if any(dot(a, a) != 3 for a in all_rays) or any(
            dot(a, b) != -1 for a, b in combinations(all_rays, 2)
        ):
            raise Impossible(f"bad bond or angle at {i}")
        hydrogens.extend((i, add(carbons[i], mul(109, w))) for w in missing)
    if bare:
        check_embedding(g, points)
        return hands, {}, carbons, []
    mins = {}

    def consider(kind, i, j, p, q):
        r = sub(p, q)
        val = dot(r, r) / 3
        if kind not in mins or val < mins[kind][0]:
            mins[kind] = (val, i, j)

    for i, j in combinations(range(len(g)), 2):
        if j not in g[i]:
            consider("CC", i, j, carbons[i], carbons[j])
    for k, (i, p) in enumerate(hydrogens):
        for j, q in enumerate(carbons):
            if i != j:
                consider("CH", j, k, q, p)
        for lidx, (j, q) in enumerate(hydrogens[:k]):
            if j != i:
                consider("HH", lidx, k, q, p)
    return hands, mins, carbons, hydrogens


def check_embedding(g: Graph, p: Points):
    """Reject coincident vertices and intersections of disjoint carbon edges."""
    if len(set(p.values())) != len(g):
        raise Impossible("duplicate sites")
    edges = [(i, j) for i, ns in enumerate(g) for j in ns if i < j]
    for (i, j), (k, lidx) in combinations(edges, 2):
        if i in (k, lidx) or j in (k, lidx):
            continue
        u, v, w = sub(p[j], p[i]), sub(p[lidx], p[k]), sub(p[k], p[i])
        normal = cross(u, v)
        if dot(normal, w):
            continue
        den = dot(normal, normal)
        if den:
            hit = (
                0 <= dot(cross(w, v), normal) <= den
                and 0 <= dot(cross(w, u), normal) <= den
            )
        elif cross(w, u) == ZERO:
            low, high = sorted((dot(w, u), dot(add(w, v), u)))
            hit = low <= dot(u, u) and high >= 0
        else:
            hit = False
        if hit:
            raise Impossible("carbon edges meet")


def possible_poles(tree, adj, forced):
    """One optional bit if every two-edge link admits the same pole pair."""
    free = {}
    for i in sorted(tree - forced.keys()):
        options = {
            tuple(sorted((r[0], r[3]))) for _, length, r, _ in adj[i] if length == 2
        }
        if len(options) == 1:
            free[i] = next(iter(options))
    for bits in product((False, True), repeat=len(free)):
        yield {**forced, **{k: free[k] for k, on in zip(free, bits, strict=True) if on}}


def witness(g, order, poles, tree, required, stats, *, bare):
    points = place(order, poles)
    hands, mins, cc, hh = measure(g, points, bare=bare)
    stats = {**stats, "boats": len(tree & poles.keys())}
    if not bare:
        stats["min_pm2"] = {kind: str(row[0]) for kind, row in mins.items()}
    for kind, (value, i, j) in mins.items():
        if value <= FLOORS[kind]:
            raise Impossible(f"{kind} contact {i},{j}")
    choices = {required[k] * hands[k] for k in required}
    if len(choices) > 1:
        raise Impossible("inconsistent relative hands")
    sign = next(iter(choices), 1)

    def coords(p):
        return [str(sign * x) for x in p]

    return {
        "status": "yes",
        **stats,
        "labelled_orbits_SO3": 1 if choices else 2,
        "hands": [[k, sign * h] for k, h in hands.items()],
        "C": [coords(p) for p in cc],
        **({} if bare else {"H": [[i, coords(p)] for i, p in hh]}),
    }


def solve(data: dict, *, bare: bool = False) -> dict:
    g, required = graph(data)
    stats = {}
    try:
        if any(len(ns) > 4 for ns in g):
            raise Impossible("carbon degree exceeds four")
        rings = hexagons(g)
        adj, poles = overlaps(rings)
        order = cover(rings, adj, len(g))
        if not order:
            return {"status": "outside", "hexagons": len(rings)}
        tree = {order[0][0]} | {step[1] for step in order}
        stats = {
            "hexagons": len(rings),
            "cover": len(tree),
            "model": "carbon" if bare else "saturated",
        }
        if not bare:
            return witness(g, order, poles, tree, required, stats, bare=False)
        tried = 0
        count = 0
        representative = None
        for proposal in possible_poles(tree, adj, poles):
            tried += 1
            try:
                found = witness(g, order, proposal, tree, required, stats, bare=True)
            except Impossible:
                continue
            count += found["labelled_orbits_SO3"]
            if representative is None:
                representative = found
        return {
            **stats,
            "status": "yes" if count else "no",
            "tried": tried,
            "labelled_orbits_SO3": count,
            "representative": representative,
        }
    except Impossible as err:
        return {"status": "no", **stats, "reason": str(err)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path)
    parser.add_argument(
        "--bare",
        action="store_true",
        help="Count embedded carbon frameworks without contact limits. Exponential in free rings.",
    )
    args = parser.parse_args()
    try:
        print(
            json.dumps(
                solve(json.loads(args.graph.read_text()), bare=args.bare), indent=2
            )
        )
    except (ValueError, TypeError, OSError) as error:
        parser.error(str(error))
