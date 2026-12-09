"""Reduce straight-bond motion constraints to the 2-core of a connected cyclic graph.

The full constitution, designated centres, endpoint parities and a single atom
correspondence must still be kept. The output describes residual geometry in
the *input atom numbering*. It is not itself a canonical chemical identifier.
"""

import argparse
from collections import deque
from fractions import Fraction
import json
from operator import index
from pathlib import Path

from alkene_ring_linking import cross, dot, embedded, sub


def tetrahedral_sign(xyz, center, ligands):
    """Sign of det(r0,r1,r2) for an ordered frame with the centre strictly inside."""
    if len(ligands) != 4 or len({center, *ligands}) != 5:
        raise ValueError(
            "expected four distinct ligand atoms different from the centre"
        )
    rays = [sub(xyz[i], xyz[center]) for i in ligands]
    # The signed 3x3 minors generate the kernel of the 3x4 matrix of rays.
    cofactors = []
    for j in range(4):
        a, b, c = [r for k, r in enumerate(rays) if k != j]
        cofactors.append((-1) ** (3 - j) * dot(a, cross(b, c)))
    if all(v > 0 for v in cofactors):
        return 1
    if all(v < 0 for v in cofactors):
        return -1
    raise ValueError(
        "degenerate tetrahedral frame or centre outside its strict interior"
    )


def residual_motion(record):
    def rational(v):
        return Fraction(v) if isinstance(v, (Fraction, str)) else index(v)

    xyz = [tuple(map(rational, p)) for p in record["xyz"]]
    n = len(record["vertex"])
    if len(xyz) != n or any(len(p) != 3 for p in xyz) or n < 3:
        raise ValueError("expected one exact three-vector per vertex")
    graph = [set() for _ in xyz]
    edges = []
    for i, j, _ in record["bonds"]:
        if not (0 <= i < n and 0 <= j < n and i != j) or j in graph[i]:
            raise ValueError("expected a simple graph")
        graph[i].add(j)
        graph[j].add(i)
        edges.append((i, j))
    seen = {0}
    todo = [0]
    while todo:
        rest = graph[todo.pop()] - seen
        seen.update(rest)
        todo.extend(rest)
    if len(seen) != n or len(edges) < n:
        raise ValueError("expected one connected graph containing a cycle")
    embedded(xyz, edges)
    centers = list(record.get("tetrahedral_centers", []))
    if any(
        type(h) is not int or not 0 <= h < n or len(graph[h]) != 4 for h in centers
    ) or len(set(centers)) != len(centers):
        raise ValueError("expected distinct four-coordinate tetrahedral centres")
    adj = [a.copy() for a in graph]
    leaves = deque(i for i, ns in enumerate(adj) if len(ns) == 1)
    while leaves:
        i = leaves.pop()
        (j,) = adj[i]
        adj[i].clear()
        adj[j].remove(i)
        if len(adj[j]) == 1:
            leaves.append(j)
    core = [i for i, ns in enumerate(adj) if ns]
    constraints = []
    frames = []
    for h in sorted(centers):
        # For d=3 put the suppressed ligand last, so the determinant on
        # the three retained rays is exactly the stored frame sign.
        ligands = sorted(adj[h]) + sorted(graph[h] - adj[h])
        sign = tetrahedral_sign(xyz, h, ligands)
        frames.append(dict(center=h, ligands=ligands, sign=sign))
        if len(adj[h]) >= 3:
            constraints.append(dict(center=h, ligands=sorted(adj[h]), sign=sign))
    return dict(
        core_vertices=core,
        core_edges=sorted([sorted(e) for e in edges if adj[e[0]] and adj[e[1]]]),
        endpoint_frames=frames,
        motion_constraints=constraints,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "input",
        type=Path,
        help="JSON graph with exact coordinates and tetrahedral_centers",
    )
    print(
        json.dumps(
            residual_motion(json.loads(parser.parse_args().input.read_text())), indent=2
        )
    )
