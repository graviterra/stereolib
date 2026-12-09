"""Complete component names for straight-bond cyclic graphs with at most six 2-core vertices.

Rational Cartesian coordinates, variable lengths/angles, and optional persistent
explicit tetrahedral frames. See docs/papers/six-vertex-ring-motion.md.
"""

import argparse
from collections import deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, permutations, product
import json
from pathlib import Path
from alkene_ring_linking import cross, dot, sub
from single_ring_name import chemically_rooted
from tetrahedral_ring_core import residual_motion

V = tuple(range(6))
QUADS = tuple(combinations(V, 4))
IDX = {q: i for i, q in enumerate(QUADS)}
COMPS = tuple(tuple(i for i in V if i not in q) for q in QUADS)


def parity(seq):
    return -1 if sum(a > b for a, b in combinations(seq, 2)) % 2 else 1


@lru_cache(maxsize=1)
def gale_catalogue():
    """All oriented affine order types of six labelled points in general position in R3."""
    out = {}
    for order in permutations(range(1, 6)):
        for s in product((-1, 1), repeat=5):
            z = [(1, 0)] * 6
            for k, (i, sgn) in enumerate(zip(order, s), 1):
                z[i] = (sgn, sgn * k)

            def det(i, j):
                return z[i][0] * z[j][1] - z[j][0] * z[i][1]

            # A positive length for each vector can make their sum zero iff
            # they positively span the plane. No collinear pair occurs here.
            if any(all(det(i, j) > 0 for j in V if j != i) for i in V):
                continue
            m = sum(
                1 << i
                for i, (q, (a, b)) in enumerate(zip(QUADS, COMPS))
                if (-1) ** sum(q) * det(a, b) > 0
            )
            out[m] = tuple(z)
    return out


@lru_cache(maxsize=1)
def uniform_masks():
    return frozenset(gale_catalogue())


def realize(z):
    """Construct exact coordinates by positive dependencies and two-by-two elimination.

    Also accepts a simple wall, with one equal projective direction.
    """

    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]

    length = [0] * 6
    for i, j, k in combinations(V, 3):
        ds = [det(z[j], z[k]), det(z[k], z[i]), det(z[i], z[j])]
        if min(ds) > 0 or max(ds) < 0:
            for v, d in zip((i, j, k), ds):
                length[v] += abs(d)
    for i, j in combinations(V, 2):
        if not det(z[i], z[j]) and sum(a * b for a, b in zip(z[i], z[j])) < 0:
            coord = 0 if z[i][0] else 1
            length[i] += abs(z[j][coord])
            length[j] += abs(z[i][coord])
    if min(length) <= 0:
        raise ValueError("no full-support positive dependence")
    g = [(a * l, b * l) for (a, b), l in zip(z, length)]
    assert tuple(map(sum, zip(*g))) == (0, 0)
    a, b = next((a, b) for a, b in combinations(V, 2) if det(g[a], g[b]))
    rest = [i for i in V if i not in (a, b)]
    D = det(g[a], g[b])
    points = [[0, 0, 0] for i in V]
    for k, i in enumerate(rest[1:]):
        points[i][k] = D
        points[a][k] = -det(g[i], g[b])
        points[b][k] = -det(g[a], g[i])
    # Match the orientation of the complementary minors (y reflection only if needed).
    if orient([points[i] for i in rest]) * ((-1) ** sum(rest) * D) < 0:
        for p in points:
            p[1] = -p[1]
    return points


def orient(points):
    return dot(
        sub(points[1], points[0]),
        cross(sub(points[2], points[0]), sub(points[3], points[0])),
    )


def regular_mask(points):
    """Signs after one common, sufficiently small, positive moment-curve perturbation."""

    def sign(q):
        base = [sub(points[j], points[q[0]]) for j in q[1:]]
        moment = [(i, i * i, i**3) for i in V]
        dev = [sub(moment[j], moment[q[0]]) for j in q[1:]]
        c = [0] * 4
        for eps in product((0, 1), repeat=3):
            a, b, d = [(dev if e else base)[i] for i, e in enumerate(eps)]
            c[sum(eps)] += dot(a, cross(b, d))
        return next(v > 0 for v in c if v)

    m = sum(1 << i for i, q in enumerate(QUADS) if sign(q))
    if m not in uniform_masks():
        raise AssertionError("missing realizable order type")
    return m


def minor(mask, order):
    return parity(order) * (1 if mask >> IDX[tuple(sorted(order))] & 1 else -1)


@lru_cache(maxsize=1)
def wall_neighbors():
    """For each actual shared wall, return the two obstructing diagonals, if any."""
    masks = uniform_masks()
    answer = {}
    for m in masks:
        adj = []
        for i, q in enumerate(QUADS):
            w = m ^ (1 << i)
            if w not in masks:
                continue
            t = COMPS[i][0]
            # Unique dependence of the four planar points at a simple wall.
            pos = []
            neg = []
            for k, x in enumerate(q):
                r = (t, *(j for j in q if j != x))
                (pos if (-1) ** k * minor(m, r) > 0 else neg).append(x)
            obstruction = (tuple(pos), tuple(neg)) if len(pos) == 2 else None
            adj.append((i, w, obstruction))
        answer[m] = tuple(adj)
    return answer


@lru_cache(maxsize=64)
def component_labels(edges, fixed):
    """Least uniform sign mask in each component. fixed is a set of minor INDICES."""
    labels = {}
    for start in sorted(uniform_masks()):
        if start in labels:
            continue
        labels[start] = start
        queue = deque([start])
        while queue:
            u = queue.pop()
            for i, v, obs in wall_neighbors()[u]:
                if (
                    v in labels
                    or i in fixed
                    or (obs and all(edge in edges for edge in obs))
                ):
                    continue
                labels[v] = start
                queue.append(v)
    return labels


def input_data(record):
    red = residual_motion(record)
    core = red["core_vertices"]
    if len(core) > 6:
        raise ValueError("at most six 2-core vertices supported")
    # Separate user relation names and coordinate-derived tetrahedral facts.
    rel = [
        (json.dumps(["user", label]), args)
        for label, args in record.get("relations", ())
    ]
    for frame in red["endpoint_frames"]:
        for perm in permutations(range(4)):
            if parity(perm) * frame["sign"] > 0:
                rel.append(
                    ("tetra", [frame["center"], *(frame["ligands"][i] for i in perm)])
                )
    gates = []
    simplex_sites = record.get("ligand_simplex_centers", [])
    if len(set(simplex_sites)) != len(simplex_sites):
        raise ValueError("duplicate ligand-simplex centre")
    for h in simplex_sites:
        if type(h) is not int or h not in core:
            raise ValueError("ligand-simplex centre must be a core vertex")
        ns = sorted(j if i == h else i for i, j, _ in record["bonds"] if h in (i, j))
        if len(ns) != 4 or not set(ns) <= set(core):
            raise ValueError(
                "four explicit core ligands required for a ligand-simplex centre"
            )
        vol = orient([tuple(map(Fraction, record["xyz"][i])) for i in ns])
        if not vol:
            raise ValueError("degenerate ligand simplex")
        gates.append(ns)
        for perm in permutations(range(4)):
            if parity(perm) * vol > 0:
                rel.append(("ligand-simplex", [h, *(ns[i] for i in perm)]))
    return red, rel, gates


@lru_cache(maxsize=16)
def bare_orders(vertex, bonds, core):
    least = None
    orders = []
    for order in permutations(core):
        ids = {v: i + 1 for i, v in enumerate(order)}
        colors = [(label, ids.get(i, 0)) for i, label in enumerate(vertex)]
        key = chemically_rooted(colors, bonds, (), -1, -1)
        if least is None or key < least:
            least = key
            orders = [order]
        elif key == least:
            orders.append(order)
    return least, tuple(orders)


def name(record):
    red, rel, gates = input_data(record)
    core = tuple(red["core_vertices"])
    best = None
    orders = []
    # Determine the canonical numbering of the bare constitution first.
    # It is cheap to cache across configurations of the same compound.
    bonds = tuple(
        sorted((min(i, j), max(i, j), label) for i, j, label in record["bonds"])
    )
    bare, candidates = bare_orders(tuple(record["vertex"]), bonds, core)
    for order in candidates:
        ids = {v: i + 1 for i, v in enumerate(order)}
        colors = [(label, ids.get(i, 0)) for i, label in enumerate(record["vertex"])]
        key = chemically_rooted(colors, bonds, rel, -1, -1) if rel else bare
        if best is None or key < best:
            best = key
            orders = [order]
        elif key == best:
            orders.append(order)
    xyz = [tuple(map(Fraction, record["xyz"][v])) for v in core]
    base = max(abs(x) for p in xyz for x in p) + 1
    # Free isolated auxiliary points do not constrain paths of the actual graph.
    padding = [
        (base * (i + 2), base * (i + 2) ** 2, base * (i + 2) ** 3)
        for i in range(6 - len(core))
    ]
    # Make a generic realization once, before applying any reindexing.
    original = regular_mask(xyz + padding)
    ids = {v: i for i, v in enumerate(core)}
    names = []
    for order in orders:
        inv = {v: i for i, v in enumerate(order)}
        edges = frozenset(tuple(sorted((inv[a], inv[b]))) for a, b in red["core_edges"])
        fixed = frozenset(
            IDX[tuple(sorted(inv[x] for x in (c["center"], *triple)))]
            for c in red["motion_constraints"]
            for triple in combinations(c["ligands"], 3)
        )
        fixed = fixed | frozenset(IDX[tuple(sorted(inv[j] for j in q))] for q in gates)
        perm = tuple(ids[v] for v in order) + V[len(order) :]
        m = sum(
            1 << i
            for i, q in enumerate(QUADS)
            if minor(original, tuple(perm[j] for j in q)) > 0
        )
        names.append(component_labels(edges, fixed)[m])
    return {
        "schema": "six-core-motion-1",
        "chemistry": (bare, best),
        "component": min(names),
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("input", type=Path)
    print(
        json.dumps(
            name(json.loads(p.parse_args().input.read_text())), separators=(",", ":")
        )
    )
