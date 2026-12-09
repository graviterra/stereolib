"""Construct crossing-free motions for labelled two-pole cages with free bridgeheads.

Rows 0,1 are the poles. Every later vertex is joined to both poles and has no
other core bonds. The optional pole-to-pole bond uses no intermediate vertex.
Paths use exact rational coordinates in a positively oriented affine chart.
"""

from fractions import Fraction
from itertools import combinations
from math import lcm
from operator import index

from alkene_ring_linking import cross, dot, embedded, sub


def _points(points):
    return [
        tuple(
            Fraction(v) if isinstance(v, (str, Fraction)) else Fraction(index(v))
            for v in row
        )
        for row in points
    ]


def bonds(n, direct=False):
    return [(p, i) for p in (0, 1) for i in range(2, n + 2)] + (
        [(0, 1)] if direct else []
    )


def _det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def normalized_path(points, *, direct=False):
    """Return a piecewise-affine path from a normalized input to a planar standard form.

    The initial affine chart has positive determinant and sends the prescribed
    poles to (0,0,0) and (0,0,1). All n+2 atom rows retain their original order.
    """
    p = _points(points)
    if len(p) < 3 or any(len(v) != 3 for v in p) or p[0] == p[1]:
        raise ValueError("expected two distinct poles and one or more bridge atoms")
    embedded(p, bonds(len(p) - 2, direct))
    w = sub(p[1], p[0])
    e = cross(w, (1, 0, 0) if w[1] or w[2] else (0, 1, 0))
    f = cross(w, e)
    base = [
        (dot(e, d), dot(f, d), dot(w, d) / dot(w, w)) for d in (sub(v, p[0]) for v in p)
    ]
    frames = [base]
    # Put all bridge atoms into distinct angular half-planes. Degenerate
    # parallel, antiparallel and zero transverse vectors are allowed initially.
    u = [v[:2] for v in base[2:]]
    k = 0
    while any(any(r) and not _det((1, k), r) for r in u):
        k += 1
    diff = [
        (-(j + 1) * y, (j + 1) * x) if (x or y) else (1, k)
        for j, (x, y) in enumerate(u)
    ]
    den = 2
    for i, j in combinations(range(len(u)), 2):
        c = (
            _det(u[i], u[j]),
            _det(u[i], diff[j]) + _det(diff[i], u[j]),
            _det(diff[i], diff[j]),
        )
        m = next(t for t, v in enumerate(c) if v)
        den = max(den, 2 + sum(abs(q) for q in c[m + 1 :]) // abs(c[m]))
    q = [
        *base[:2],
        *(
            (x + dx / Fraction(den), y + dy / Fraction(den), z)
            for (x, y, z), (dx, dy) in zip(base[2:], diff, strict=True)
        ),
    ]
    frames.append(q)
    # Keep every arm on its own page while reaching the common halfway height
    # and choosing a distinct L1 radius. The latter makes subsequent page
    # coincidences harmless.
    half = Fraction(1, 2)
    q = [
        *q[:2],
        *(
            (i * x / (abs(x) + abs(y)), i * y / (abs(x) + abs(y)), half)
            for i, (x, y, _) in enumerate(q[2:], 1)
        ),
    ]
    frames.append(q)
    for j in range(2, len(q)):
        x, y, _ = q[j]
        r = j - 1
        # Walk around the diamond boundary using straight segments.
        stops = []
        if y < 0 and x < 0:
            stops.extend(((0, -r), (r, 0)))
        elif y < 0:
            stops.append((r, 0))
        elif x < 0:
            stops.extend(((0, r), (r, 0)))
        else:
            stops.append((r, 0))
        for a, b in stops:
            if q[j] != (a, b, half):
                q = q.copy()
                q[j] = (a, b, half)
                frames.append(q)
    return frames


def _tet(p):
    a, b, c, d = p
    return dot(sub(b, a), cross(sub(c, a), sub(d, a)))


def four_bridge_component(points):
    """Return tetrahedron orientation and lower index pair for two strictly interior poles of K2,4."""
    p = _points(points)
    if len(p) != 6 or any(len(row) != 3 for row in p):
        raise ValueError("expected six 3D vertices, the two poles first")
    a, b, *v = p
    det = _tet(v)
    if not det:
        raise ValueError("the four shared ligands must span a tetrahedron")

    def coord(x):
        return [_tet(v[:i] + [x] + v[i + 1 :]) / det for i in range(4)]

    aa, bb = coord(a), coord(b)
    if min(*aa, *bb) <= 0:
        raise ValueError(
            "both bridgeheads must lie strictly inside the shared ligand tetrahedron"
        )
    ratios = [y / x for x, y in zip(aa, bb, strict=True)]
    order = sorted(range(4), key=ratios.__getitem__)
    if ratios[order[1]] == ratios[order[2]]:
        raise ValueError("crossing or overlap of two straight bonds")
    return (1 if det > 0 else -1), tuple(sorted(order[:2]))


def integral_frames(path):
    """Clear one common denominator over the whole rational waypoint path."""
    den = lcm(
        *(Fraction(v).denominator for frame in path for row in frame for v in row)
    )
    return [[[int(v * den) for v in row] for row in frame] for frame in path]


def four_bridge_name(record):
    """Canonical name for a K2,4 core with both bridgeheads designated strict."""
    from itertools import permutations

    from short_ring_motion_name import TETRAHEDRAL_RELATION, tetrahedral_relations
    from single_ring_name import chemically_rooted
    from tetrahedral_ring_core import residual_motion

    reduced = residual_motion(record)
    adj = {h: set() for h in reduced["core_vertices"]}
    for i, j in reduced["core_edges"]:
        adj[i].add(j)
        adj[j].add(i)
    poles = [h for h, ns in adj.items() if len(ns) == 4]
    apices = [h for h, ns in adj.items() if len(ns) == 2]
    if (
        len(adj) != 6
        or len(poles) != 2
        or len(apices) != 4
        or any(adj[h] != set(apices) for h in poles)
    ):
        raise ValueError("expected a K2,4 core without a pole-to-pole bond")
    centers = record.get("tetrahedral_centers", ())
    if not set(poles) <= set(centers):
        raise ValueError("both bridgeheads must be designated strict")
    xyz = _points(record["xyz"])
    rel = list(record.get("relations", ()))
    frame = "$two-pole-ring-motion/apex-order"
    if any(label in (frame, TETRAHEDRAL_RELATION) for label, _ in rel):
        raise ValueError("reserved geometric relation name")
    rel.extend(tetrahedral_relations(xyz, record["bonds"], centers))
    candidates = []
    for a, b in permutations(poles):
        for row in permutations(apices):
            graph = chemically_rooted(
                record["vertex"], record["bonds"], [*rel, (frame, row)], a, b
            )
            value = four_bridge_component([xyz[h] for h in (a, b, *row)])
            candidates.append((graph, value))
    graph, value = min(candidates)
    return {
        "schema": "four-bridge-motion-1",
        "rooted_incidence": graph,
        "component": value,
    }
