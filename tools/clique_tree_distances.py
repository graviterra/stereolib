"""Minimum ordinary distances for a tree of complete distance graphs.

Generic labelled 3-D placements, no image. "pieces" lists the atom labels
of each clique, "links" the tree edges between piece indices. Neighbours
share at least d labels (d = "dimension", default 3). Each atom occurs
in a connected subtree. A piece has the sign of an ordered full-dimensional simplex.
Optional "products" gives lists of piece indices, one even list per queried
product (repetition allowed). Omit it to recover the entire labelled shape
up to Euclidean congruence. Additional known pairs go in "known".
Use --linear to export the equivalent binary problem. Repeated and larger
interfaces use an exact solver with potentially exponential running time.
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
    if type(data) is not dict or set(data) - {
        "pieces",
        "links",
        "products",
        "known",
        "dimension",
    }:
        raise ValueError("expected a clique tree")
    d = data.get("dimension", 3)
    if type(d) is not int or d < 1:
        raise ValueError("expected a positive dimension")
    pieces = rows(data.get("pieces"))
    links = rows(data.get("links"))
    n = len(pieces)
    if (
        not n
        or len(links) != n - 1
        or any(len(p) <= d or len(set(p)) != len(p) for p in pieces)
    ):
        raise ValueError(
            "expected nonempty tree of cliques with at least d+1 distinct atoms each"
        )
    bags = [set(p) for p in pieces]
    adj = [set() for _ in pieces]
    for edge in links:
        if len(edge) != 2 or max(edge) >= n:
            raise ValueError("invalid tree link")
        a, b = edge
        tri = frozenset(bags[a] & bags[b])
        if a == b or len(tri) < d:
            raise ValueError("each link needs at least d shared labels")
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


def experiment(data):
    """Compile each ordinary reading to its bundle of separator parity rows."""
    from itertools import combinations

    bags, order, parent, owner = tree(data)
    d = data.get("dimension", 3)
    codes = [0] * len(bags)
    masks = defaultdict(int)
    count = 0
    for i in order[1:]:
        p = parent[i]
        codes[i] = codes[p]
        overlap = frozenset(bags[i] & bags[p])
        if len(overlap) == d:
            codes[i] |= 1 << count
            masks[overlap] |= 1 << count
            count += 1

    def observe(a, b):
        if a == b or a not in owner or b not in owner:
            raise ValueError("invalid atom pair")
        path = codes[owner[a]] ^ codes[owner[b]]
        return [
            path & mask
            for s, mask in masks.items()
            if a not in s and b not in s and path & mask
        ]

    fixed = []
    for pair in rows(data.get("known", [])):
        if len(pair) != 2:
            raise ValueError("invalid atom pair")
        fixed.extend(observe(*pair))
    if "products" in data:
        target = []
        for word in rows(data["products"]):
            if len(word) % 2 or any(i >= len(bags) for i in word):
                raise ValueError("each product must be even and use existing pieces")
            row = 0
            for i in word:
                row ^= codes[i]
            target.append(row)
    else:
        target = [1 << i for i in range(count)]
    candidates = {}
    for pair in combinations(sorted(owner), 2):
        values = tuple(observe(*pair))
        if values:
            candidates.setdefault(values, pair)
    return {
        "dimension": count,
        "known": fixed,
        "target": target,
        "sensors": [list(k) for k in candidates],
    }, list(candidates.values())


def general_panel(data):
    from linear_observations import solve

    problem, pairs = experiment(data)
    result = solve(problem)
    if not result["feasible"]:
        raise ArithmeticError("all pair distances must determine the shape")
    return {
        "shape_bits": problem["dimension"],
        "pairs": [pairs[i] for i in result["selected"]],
        **result,
    }


def panel(data):
    bags, order, parent, owner = tree(data)
    faces = {frozenset(bags[i] & bags[parent[i]]) for i in order[1:]}
    if len(faces) != len(bags) - 1 or any(
        len(face) != data.get("dimension", 3) for face in faces
    ):
        return general_panel(data)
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
    parser.add_argument("--linear", action="store_true")
    args = parser.parse_args()
    data = read_json(args.input)
    if args.linear:
        problem, pairs = experiment(data)
        result = {"problem": problem, "pairs": pairs, "solution": general_panel(data)}
    else:
        result = panel(data)
    print(json.dumps(result, indent=2))
