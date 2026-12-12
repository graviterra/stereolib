"""Solve a finite registered integer-depth problem, reading JSON from a file or stdin.

Input {"vertices": 3, "edges": [[0,1,2,1],[1,2,0,0]]}. Each edge [u,v,b,r]
requires h[v]-h[u] in b-r, b-r+2, ..., b+r. Vertex numbers start at zero,
b is any integer, and r is a nonnegative integer. Heights have arbitrary
origin in each component. To fix heights relative to a reference vertex a,
add [a,v,desired_height,0] and subtract h[a] from the returned heights.
Optional "query": [u,v] returns the exact attainable values of h[v]-h[u]
as inclusive minimum, maximum and step. Null bounds mean all integers.

A conflict cycle lists [edge_index,direction] in traversal order. Direction
+1 follows the input edge and -1 reverses it. A parity conflict has odd sum
of b-r. A bound conflict has negative sum of direction*b+r. Only the given
integer constraints are tested; chemical geometry must supply their values.
Feasibility requires and suffices that every cycle has even parity sum and
absolute signed drift sum at most its sum of radii.
"""
import argparse
import json
import sys
from collections import deque
from pathlib import Path

Step = tuple[int, int]
Parent = tuple[int, int, int] | None
Arc = tuple[int, int, int, int, int]


def _parity_cycle(u: int, v: int, edge: Step, parents: list[Parent]) -> list[Step]:
    """Close u->v by the tree path v->u, dropping the shared ancestor chain."""
    ancestors = {u: 0}
    toward_u = []
    while (parent := parents[u]) is not None:
        u, index, sign = parent
        toward_u.append((index, sign))
        ancestors[u] = len(toward_u)
    from_v = []
    while v not in ancestors:
        parent = parents[v]
        assert parent is not None
        v, index, sign = parent
        from_v.append((index, -sign))
    return [edge, *from_v, *reversed(toward_u[:ancestors[v]])]


def _negative_cycle(vertex: int, parents: list[Parent]) -> list[Step]:
    """After n relaxing passes, n predecessor steps enter a negative cycle."""
    for _ in parents:
        parent = parents[vertex]
        assert parent is not None
        vertex = parent[0]
    start = vertex
    backwards = []
    while True:
        parent = parents[vertex]
        assert parent is not None
        vertex, index, sign = parent
        backwards.append((index, sign))
        if vertex == start:
            return backwards[::-1]


def _distance(vertices: int, arcs: list[Arc], source: int, dest: int) -> int | None:
    """Shortest oriented upper-bound path on a graph already known feasible."""
    distances: list[int | None] = [None] * vertices
    distances[source] = 0
    for _ in range(vertices - 1):
        changed = False
        for u, v, _, _, bound in arcs:
            start, end = distances[u], distances[v]
            if start is not None and (end is None or start + bound < end):
                distances[v] = start + bound
                changed = True
        if not changed:
            break
    return distances[dest]


def solve(vertices: int, edges: list, query: tuple | list | None = None) -> dict:
    """Return feasible heights or an oriented cycle certifying a conflict."""
    if type(vertices) is not int or vertices < 0 or not isinstance(edges, (list, tuple)):
        raise ValueError("expected a nonnegative vertex count and a list of edges")
    if query is not None and (not isinstance(query, (tuple, list)) or len(query) != 2
                              or any(type(v) is not int or not 0 <= v < vertices for v in query)):
        raise ValueError("query needs two vertex indices [u,v]")
    adjacency = [[] for _ in range(vertices)]
    arcs = []
    for i, edge in enumerate(edges):
        if (not isinstance(edge, (list, tuple)) or len(edge) != 4
                or any(type(x) is not int for x in edge)):
            raise ValueError(f"edge {i} needs four integers [u,v,b,r]")
        u, v, b, r = edge
        if not (0 <= u < vertices and 0 <= v < vertices and r >= 0):
            raise ValueError(f"invalid endpoint or negative radius at edge {i}")
        for source, dest, sign in ((u, v, 1), (v, u, -1)):
            bound = sign*b + r
            adjacency[source].append((dest, i, sign, bound % 2))
            arcs.append((source, dest, i, sign, bound))

    heights = [0] * vertices
    visited = set()
    parents: list[Parent] = [None] * vertices
    for root in range(vertices):
        if root in visited:
            continue
        visited.add(root)
        queue = deque([root])
        while queue:
            u = queue.popleft()
            for v, i, sign, parity in adjacency[u]:
                candidate = heights[u] ^ parity
                if v not in visited:
                    visited.add(v)
                    parents[v] = (u, i, sign)
                    heights[v] = candidate
                    queue.append(v)
                elif heights[v] != candidate:
                    return {"feasible": False, "conflict": "parity",
                            "cycle": _parity_cycle(u, v, (i, sign), parents)}

    # Start Bellman-Ford at a consistent set of parities. Every relaxation
    # preserves them because each oriented upper bound has the edge parity.
    pred: list[Parent] = [None] * vertices
    changed = None
    for _ in range(vertices):
        changed = None
        for u, v, i, sign, bound in arcs:
            if heights[v] > heights[u] + bound:
                heights[v] = heights[u] + bound
                pred[v] = (u, i, sign)
                changed = v
        if changed is None:
            break
    if changed is not None:
        return {"feasible": False, "conflict": "bound", "cycle": _negative_cycle(changed, pred)}
    result = {"feasible": True, "heights": heights}
    if query is not None:
        u, v = query
        upper = _distance(vertices, arcs, u, v)
        if upper is None:
            result["range"] = {"minimum": None, "maximum": None, "step": 1}
        else:
            reverse = _distance(vertices, arcs, v, u)
            assert reverse is not None  # Both orientations of each edge exist.
            # Pinning the difference to any value of this parity in the interval
            # adds two opposite arcs; neither can close a negative cycle.
            result["range"] = {"minimum": -reverse, "maximum": upper, "step": 2}
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("input", nargs="?", type=Path)
    args = parser.parse_args()
    try:
        data = json.loads(args.input.read_text() if args.input else sys.stdin.read())
        if not isinstance(data, dict) or set(data) not in ({"vertices", "edges"}, {"vertices", "edges", "query"}):
            raise ValueError("expected vertices, edges and an optional query")
        print(json.dumps(solve(data["vertices"], data["edges"], data.get("query"))))
    except (ValueError, OSError) as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
