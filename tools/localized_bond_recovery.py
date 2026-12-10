"""Recover indexed bond orders from copy inventories and selected bond readings.

An unaveraged emitter reports its excess order by neighbour element. A merged
emitter reports a single overall excess. Split the vertices accordingly, then
use a spanning tree (plus an odd cycle where available) in each component
of the resulting incidence graph. The remaining edges are the measurements.
"""
from collections import defaultdict, deque


def _edge(u, v):
    return (u, v) if u < v else (v, u)


def _incidences(elements, edges, merged):
    n = len(elements)
    if any(type(v) is not int or not 0 <= v < n for v in merged):
        raise ValueError("Invalid merged emitter")
    physical = set()
    for u, v in edges:
        if type(u) is not int or type(v) is not int or not (0 <= u < n and 0 <= v < n):
            raise ValueError("Expected integer vertex indices")
        edge = _edge(u, v)
        if u == v or edge in physical:
            raise ValueError("Expected distinct simple edges")
        physical.add(edge)
    slots = {}
    lifted = {}
    for u, v in sorted(physical):
        a = u, None if u in merged else elements[v]
        b = v, None if v in merged else elements[u]
        i = slots.setdefault(a, len(slots))
        j = slots.setdefault(b, len(slots))
        lifted[u, v] = _edge(i, j)
    return slots, lifted


def _neighbors(edges):
    adj = defaultdict(set)
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    return adj


def _measured(adj):
    selected = set()
    depth = {}
    for start in sorted(adj):
        if start in depth:
            continue
        depth[start] = 0
        todo = deque([start])
        tree, chords = set(), set()
        while todo:
            v = todo.popleft()
            for w in sorted(adj[v]):
                edge = _edge(v, w)
                if w not in depth:
                    depth[w] = depth[v] + 1
                    tree.add(edge)
                    todo.append(w)
                elif edge not in tree:
                    chords.add(edge)
        odd = next((e for e in sorted(chords) if depth[e[0]] % 2 == depth[e[1]] % 2), None)
        if odd is not None:
            chords.remove(odd)
        selected.update(chords)
    return selected


def measuring_edges(elements, edges, *, merged=()):
    """Return sufficient physical readings of minimum number in the real relaxation."""
    _, lifted = _incidences(elements, edges, set(merged))
    selected = _measured(_neighbors(lifted.values()))
    return tuple(e for e, expanded in lifted.items() if expanded in selected)


def recover_orders(elements, edges, excess, readings, *, merged=()):
    """Recover every order (1, 2 or 3), or reject an inconsistent observation.

    readings must specify exactly the canonical physical edges in measuring_edges.
    At a merged vertex only the total number of extra copies is used.
    """
    if len(elements) != len(excess):
        raise ValueError("Expected one excess inventory per vertex")
    merged = set(merged)
    slots, lifted = _incidences(elements, edges, merged)
    adj = _neighbors(lifted.values())
    residual = [0] * len(slots)
    for v, row in enumerate(excess):
        for element, count in row.items():
            key = v, None if v in merged else element
            if type(count) is not int or count < 0 or (count and key not in slots):
                raise ValueError("Invalid excess count or missing incidence")
            if count:
                residual[slots[key]] += count
    measured = _measured(adj)
    required = {e for e, expanded in lifted.items() if expanded in measured}
    if readings.keys() != required:
        raise ValueError("Supply exactly the bonds returned by measuring_edges")

    solved = {}
    def assign(u, v, x):
        if type(x) is not int or not 0 <= x <= 2:
            raise ValueError("Inconsistent localized bond-order observations")
        adj[u].remove(v)
        adj[v].remove(u)
        residual[u] -= x
        residual[v] -= x
        solved[_edge(u, v)] = x + 1

    for e, order in readings.items():
        if type(order) is not int:
            raise ValueError("Expected integer bond orders")
        assign(*lifted[e], order - 1)
    leaves = deque(v for v in adj if len(adj[v]) == 1)
    while leaves:
        u = leaves.popleft()
        if len(adj[u]) == 1:
            v = next(iter(adj[u]))
            assign(u, v, residual[u])
            if len(adj[v]) == 1:
                leaves.append(v)
    for start in adj:
        if not adj[start]:
            continue
        vertices = [start]
        prev, cur = start, next(iter(adj[start]))
        while cur != start:
            vertices.append(cur)
            (nxt,) = adj[cur] - {prev}
            prev, cur = cur, nxt
        # Twice the first edge equals an alternating sum of the odd cycle's demands.
        backwards = [start, *reversed(vertices[1:])]
        value = sum((-1)**i * residual[v] for i, v in enumerate(backwards))
        if value % 2:
            raise ValueError("Odd-cycle demands require a nonintegral bond order")
        x = value // 2
        for i, u in enumerate(vertices):
            v = vertices[(i + 1) % len(vertices)]
            assign(u, v, x)
            x = residual[v]
    if any(residual):
        raise ValueError("No bond-order assignment has the recorded inventories")
    return {e: solved[expanded] for e, expanded in lifted.items()}
