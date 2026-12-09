"""Boundary fans for simultaneous strict containment at four-coordinate vertices."""

import itertools
from collections import deque
from dataclasses import dataclass
from operator import index


@dataclass(frozen=True)
class BoundaryFan:
    """Maximum disjoint paths and, for a deficient center, a minimum separating set."""

    center: int
    paths: tuple[tuple[int, ...], ...]
    cut: tuple[int, ...] | None

    @property
    def full(self):
        return len(self.paths) == 4


def _network_fan(neighbors, marked, root):
    n = len(neighbors)
    sink = 2 * n
    source = 2 * root + 1
    residual = [{} for _ in range(sink + 1)]
    capacity = {}

    def arc(i, j, cap):
        capacity[i, j] = cap
        residual[i][j] = cap
        residual[j][i] = 0

    for i, row in enumerate(neighbors):
        if i != root:
            arc(2 * i, 2 * i + 1, 1)
        if i not in marked:
            arc(2 * i + 1, sink, n + 1)
            continue
        for j in row:
            if j != root:
                arc(2 * i + 1, 2 * j, n + 1)

    def trace(adjacency):
        parent = {source: source}
        todo = deque([source])
        while todo and sink not in parent:
            i = todo.popleft()
            for j, cap in adjacency[i].items():
                if cap > 0 and j not in parent:
                    parent[j] = i
                    todo.append(j)
        if sink not in parent:
            return [], set(parent)
        route = [sink]
        while route[-1] != source:
            route.append(parent[route[-1]])
        return list(reversed(route)), set(parent)

    count = 0
    while count < 4:
        route, reachable = trace(residual)
        if not route:
            break
        for i, j in itertools.pairwise(route):
            residual[i][j] -= 1
            residual[j][i] += 1
        count += 1
    cut = None
    if count < 4:
        cut = tuple(
            i for i in range(n) if 2 * i in reachable and 2 * i + 1 not in reachable
        )
        assert len(cut) == count
    flow = [{} for _ in residual]
    for (i, j), cap in capacity.items():
        flow[i][j] = cap - residual[i][j]
    paths = []
    for _ in range(count):
        route, _ = trace(flow)
        assert route
        for i, j in itertools.pairwise(route):
            flow[i][j] -= 1
        paths.append((root, *(v // 2 for v in route[1:-1] if v % 2 == 0)))
    return BoundaryFan(root, tuple(paths), cut)


def boundary_fans(vertex_count, bonds, centers):
    """Find four paths from each designated vertex to distinct unmarked vertices.

    Paths stop on first reaching the boundary. For *each* marked root they
    share only the root; distinct roots' separate fans may use the same atoms.
    A failed fan includes a minimum vertex cut, which may contain boundary
    atoms. Only finite simple undirected graphs and four-coordinate selected
    centers are supported. No isotope or coordinate input is used.
    """
    n = index(vertex_count)
    if n < 0:
        raise ValueError("negative vertex count")
    adj = [set() for _ in range(n)]
    for a, b in bonds:
        i, j = index(a), index(b)
        if not (0 <= i < n and 0 <= j < n) or i == j or j in adj[i]:
            raise ValueError("invalid or duplicate bond")
        adj[i].add(j)
        adj[j].add(i)
    marked = frozenset(map(index, centers))
    if any(i < 0 or i >= n or len(adj[i]) != 4 for i in marked):
        raise ValueError("designated centers must have four distinct neighbours")
    return {
        i: _network_fan(tuple(tuple(sorted(row)) for row in adj), marked, i)
        for i in sorted(marked)
    }
