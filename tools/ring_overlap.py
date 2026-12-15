#!/usr/bin/env python3
"""Join complete local ring witnesses along a depth-first cycle basis.

The general functions take finite tables with set semantics. The JSON reader
specializes them to matched-shoulder edge-on alkene projections. Each entry
[u, v, w, letter] gives a positive integer E jump (in common units) and
letter E, Z or ?. Reversals are distinct, and Z retains both shoulder signs.
This is an exact enumerator for small bags. Ring tables can be exponential.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from collections.abc import Hashable, Iterable, Sequence
from dataclasses import dataclass
from itertools import product
from operator import itemgetter
from pathlib import Path

Scope = tuple[int, ...]
Row = tuple[Hashable, ...]


@dataclass(frozen=True)
class Bag:
    """A downward path, closed by its chord unless it is a bridge or singleton."""

    vertices: Scope
    walk: tuple[tuple[int, int], ...]  # (input edge index, traversal direction)
    closed: bool

    @property
    def edges(self) -> Scope:
        return tuple(edge for edge, _ in self.walk)


def dfs_bags(n: int, edges: Sequence[tuple[int, int]]) -> list[Bag]:
    """Undirected multigraph, input order within each adjacency list."""
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative vertex count")
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        if not all(type(x) is int and 0 <= x < n for x in (u, v)):
            raise ValueError(f"invalid endpoints on edge {i}")
        adj[u].append((v, i, 1))
        adj[v].append((u, i, -1))

    seen, used, covered = set(), set(), set()
    parent = {}
    bags = []
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        if not adj[root]:
            bags.append(Bag((root,), (), False))
        stack = [(root, iter(adj[root]))]
        while stack:
            v, items = stack[-1]
            arc = next(items, None)
            if arc is None:
                stack.pop()
                continue
            u, e, direction = arc
            if e in used:
                continue
            used.add(e)
            if u not in seen:
                parent[u] = (v, e, direction)
                seen.add(u)
                stack.append((u, iter(adj[u])))
                continue
            # This non-tree edge runs from v back to an active ancestor u.
            path, nodes = [], [v]
            while nodes[-1] != u:
                p, i, sign = parent[nodes[-1]]
                nodes.append(p)
                path.append((i, sign))
                covered.add(i)
            bags.append(
                Bag(tuple(reversed(nodes)), (*reversed(path), (e, direction)), True)
            )
    for v, (u, i, sign) in parent.items():
        if i not in covered:
            bags.append(Bag((u, v), ((i, sign),), False))
    return bags


def join_tree(scopes: Sequence[Scope]) -> list[tuple[int, int, Scope]]:
    """Maximum-overlap spanning tree in parent-before-child order, with certificate."""
    if not scopes:
        return []
    sets = list(map(set, scopes))
    if any(len(s) != len(t) for s, t in zip(sets, scopes)):
        raise ValueError("a scope repeats a variable")
    pending = set(range(1, len(sets)))
    best = [(-1, 0)] * len(sets)
    links = []
    last = 0
    while pending:
        for i in pending:
            best[i] = max(best[i], (len(sets[last] & sets[i]), -last))
        child = max(pending, key=lambda i: (best[i], -i))
        parent = -best[child][1]
        links.append((parent, child, tuple(sorted(sets[parent] & sets[child]))))
        pending.remove(child)
        last = child
    # Each variable occurring r times contributes at most r-1 to the sum.
    if sum(len(s) for _, _, s in links) != sum(map(len, sets)) - len(set.union(*sets)):
        raise ValueError("these scopes have no join tree")
    return links


@dataclass
class Joined:
    count: int
    witness: dict[int, Hashable] | None
    supported: list[set[Row]]


def _key(scope: Scope, shared: Scope):
    return itemgetter(*(scope.index(i) for i in shared)) if shared else lambda row: ()


def join(scopes: Sequence[Scope], relations: Sequence[Iterable[Row]]) -> Joined:
    """Count joint assignments, recover one and retain exactly all extendible rows."""
    if len(scopes) != len(relations):
        raise ValueError("expected one table per scope")
    if not scopes:
        return Joined(1, {}, [])
    links = join_tree(scopes)
    counts = []
    for scope, rows in zip(scopes, relations):
        table = dict.fromkeys(rows, 1)
        if any(len(row) != len(scope) for row in table):
            raise ValueError("row width differs from scope")
        counts.append(table)
    for p, c, shared in reversed(links):
        child_key, parent_key = _key(scopes[c], shared), _key(scopes[p], shared)
        ways = Counter()
        for row, multiplicity in counts[c].items():
            ways[child_key(row)] += multiplicity
        counts[p] = {
            row: n * ways[parent_key(row)]
            for row, n in counts[p].items()
            if parent_key(row) in ways
        }
    total = sum(counts[0].values())
    if not total:
        return Joined(0, None, [set() for _ in scopes])
    chosen = {0: next(iter(counts[0]))}
    for p, c, shared in links:
        child_key, parent_key = _key(scopes[c], shared), _key(scopes[p], shared)
        keys = {parent_key(row) for row in counts[p]}
        counts[c] = {row: n for row, n in counts[c].items() if child_key(row) in keys}
        needed = parent_key(chosen[p])
        chosen[c] = next(row for row in counts[c] if child_key(row) == needed)
    witness = {v: x for i, row in chosen.items() for v, x in zip(scopes[i], row)}
    return Joined(total, witness, list(map(set, counts)))


def _jump(state: int, weight: int) -> int:
    # +/-1 is a Z midpoint above/below the ports; +/-2 is an E rise/fall.
    return (state // 2) * weight if abs(state) == 2 else 0


def _letter(state: int) -> str:
    return "E" if abs(state) == 2 else "Z"


def solve(n: int, cores: Sequence[Sequence]) -> dict:
    """Return exact lift counts with one junction anchored per component."""
    endpoints, weights, choices = [], [], []
    if not isinstance(cores, (list, tuple)):
        raise TypeError("cores must be an array of four-field arrays")
    for core in cores:
        if not isinstance(core, (list, tuple)) or len(core) != 4:
            raise ValueError("expected a four-field core")
        u, v, w, letter = core
        if type(w) is not int or w <= 0 or letter not in ("E", "Z", "?"):
            raise ValueError("expected a positive integer jump and E, Z or ?")
        endpoints.append((u, v))
        weights.append(w)
        choices.append(tuple(s for s in (-2, -1, 1, 2) if letter in ("?", _letter(s))))
    bags = dfs_bags(n, endpoints)
    tables = []
    for bag in bags:
        terms = [sign * weights[i] for i, sign in bag.walk]
        rows = product(*(choices[i] for i in bag.edges))
        tables.append(
            [
                row
                for row in rows
                if not bag.closed or sum(_jump(s, w) for s, w in zip(row, terms)) == 0
            ]
        )
    answer = join([b.edges for b in bags], tables)
    labels = [set() for _ in cores]
    summary = []
    for bag, local, supported in zip(bags, tables, answer.supported):
        for row in supported:
            for i, s in zip(bag.edges, row):
                labels[i].add(_letter(s))
        summary.append(
            {
                "edges": bag.edges,
                "cycle": bag.closed,
                "local": len(local),
                "supported": len(supported),
            }
        )
    witness = None
    if answer.witness is not None:
        states = [answer.witness[i] for i in range(len(cores))]
        adj = [[] for _ in range(n)]
        for (u, v), w, s in zip(endpoints, weights, states):
            delta = _jump(s, w)
            adj[u].append((v, delta))
            adj[v].append((u, -delta))
        heights = {}
        for root in range(n):
            if root in heights:
                continue
            heights[root] = 0
            stack = [root]
            while stack:
                u = stack.pop()
                for v, delta in adj[u]:
                    h = heights[u] + delta
                    if v not in heights:
                        heights[v] = h
                        stack.append(v)
                    elif heights[v] != h:
                        raise ArithmeticError("inconsistent cycle witness")
        doubles = [
            heights[u] + heights[v] + (s * w if abs(s) == 1 else 0)
            for (u, v), s, w in zip(endpoints, states, weights)
        ]
        witness = {
            "word": "".join(map(_letter, states)),
            "junctions": [heights[v] for v in range(n)],
            "twice_alkene_heights": doubles,
        }
    return {
        "lifts": answer.count,
        "possible": ["".join(sorted(x)) for x in labels],
        "bags": summary,
        "witness": witness,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request", type=Path, help="JSON with n and cores")
    args = parser.parse_args()
    try:
        data = json.loads(args.request.read_text(encoding="utf-8"))
        if not isinstance(data, dict) or set(data) != {"n", "cores"}:
            raise ValueError("expected an object with just n and cores")
        answer = solve(data["n"], data["cores"])
    except (OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(answer, indent=2))
