"""Minimum ordinary distances for a tree of complete distance graphs.

Generic labelled 3-D placements, no image. "pieces" lists the atom labels
of each clique, "links" the tree edges between piece indices. Neighbours
share three labels, all shared triangles are distinct, and each atom occurs
in a connected subtree. A piece has the sign of an ordered tetrahedron.
Optional "products" gives lists of piece indices, one even list per queried
product (repetition allowed). Omit it to recover the entire labelled shape
up to Euclidean congruence. Additional known pairs go in "known".
"""

import argparse
import json
from collections import defaultdict
from pathlib import Path

from exact_cover import read_json


def rows(value):
    if type(value) is not list or any(
        type(row) is not list or any(type(i) is not int or i < 0 for i in row)
        for row in value
    ):
        raise ValueError("expected lists of nonnegative integer indices")
    return value


def tree(data):
    if type(data) is not dict or set(data) - {"pieces", "links", "products", "known"}:
        raise ValueError("expected a clique tree")
    pieces = rows(data.get("pieces"))
    links = rows(data.get("links"))
    n = len(pieces)
    if (
        not n
        or len(links) != n - 1
        or any(len(p) < 4 or len(set(p)) != len(p) for p in pieces)
    ):
        raise ValueError(
            "expected nonempty tree of cliques with at least four distinct atoms each"
        )
    bags = [set(p) for p in pieces]
    adj = [set() for _ in pieces]
    triangles = set()
    for edge in links:
        if len(edge) != 2 or max(edge) >= n:
            raise ValueError("invalid tree link")
        a, b = edge
        tri = frozenset(bags[a] & bags[b])
        if len(tri) != 3 or tri in triangles:
            raise ValueError("links require distinct shared triangles")
        triangles.add(tri)
        adj[a].add(b)
        adj[b].add(a)
    # Rooted DFS. Each label is introduced exactly once.
    order = []
    parent = {0: None}
    owner = {}
    visit = [0]
    while visit:
        i = visit.pop()
        order.append(i)
        for label in bags[i]:
            if label in owner and (i == 0 or label not in bags[parent[i]]):
                raise ValueError("disconnected occurrences of an atom")
            owner.setdefault(label, i)
        for j in sorted(adj[i], reverse=True):
            if j not in parent:
                parent[j] = i
                visit.append(j)
    if len(order) != n:
        raise ValueError("disconnected clique tree")
    return bags, order, parent, owner


def merge(rows, parent, child):
    """Transfer pending parities to the parent, releasing the completed child."""
    if len(rows[parent]) < len(rows[child]):
        rows[parent], rows[child] = rows[child], rows[parent]
    rows[parent] ^= rows[child]
    rows[child].clear()


def path_union(pairs, bags, owner, order, parent):
    """Paths between occurrence subtrees, indexed by the child of each edge."""
    active = [set() for _ in bags]
    for k, pair in enumerate(rows(pairs)):
        if len(pair) != 2 or pair[0] == pair[1] or any(x not in owner for x in pair):
            raise ValueError("invalid atom pair")
        for x in pair:
            active[owner[x]].symmetric_difference_update([k])
    edges = set()
    for i in reversed(order[1:]):
        p = parent[i]
        shared = bags[i] & bags[p]
        # A candidate path ends at the nearest occurrence of either atom.
        if any(
            a not in shared and b not in shared
            for a, b in (pairs[k] for k in active[i])
        ):
            edges.add(i)
        merge(active, p, i)
    return edges


def panel(data):
    bags, order, parent, owner = tree(data)
    wanted = set(order[1:])
    if "products" in data:
        toggles = [set() for _ in bags]
        for k, query in enumerate(rows(data["products"])):
            if len(query) % 2 or any(i >= len(bags) for i in query):
                raise ValueError("each product must be even and use existing pieces")
            for i in query:
                toggles[i].symmetric_difference_update([k])
        wanted.clear()
        for i in reversed(order[1:]):
            if toggles[i]:
                wanted.add(i)
            merge(toggles, parent[i], i)
    known = path_union(data.get("known", []), bags, owner, order, parent)
    need = wanted - known
    leaves = []
    pairs = []
    if need:
        # Mark both ends of every required link. An edge belongs to
        # their spanning subtree exactly when both sides contain marks.
        marked = need | {parent[i] for i in need}
        counts = [int(i in marked) for i in range(len(bags))]
        kept = defaultdict(list)
        for i in reversed(order[1:]):
            p = parent[i]
            counts[p] += counts[i]
            if 0 < counts[i] < len(marked):
                kept[i].append(p)
                kept[p].append(i)
        leaves = [i for i in order if len(kept[i]) == 1]
        terminals = [min(bags[i] - bags[kept[i][0]]) for i in leaves]
        if len(terminals) % 2:
            terminals.append(terminals[0])
        h = len(terminals) // 2
        pairs = list(zip(terminals[:h], terminals[h:], strict=True))
        if not need <= path_union(
            [list(pair) for pair in pairs], bags, owner, order, parent
        ):
            raise ArithmeticError("uncovered link")
    return {
        "required_links": [[parent[i], i] for i in sorted(need)],
        "subtree_leaves": leaves,
        "minimum": len(pairs),
        "pairs": pairs,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    print(json.dumps(panel(read_json(args.input)), indent=2))
