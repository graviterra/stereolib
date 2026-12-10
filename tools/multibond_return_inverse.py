"""Recover an integer bond multigraph from a parallel-edge occurrence tree.

This auxiliary observation expands each fresh neighbour once per incident edge
and omits only the particular edge just traversed. Other edges to the immediate
parent are depth-marked returns. This differs from CIP terminal bond copies.
Finite connected loopless undirected multigraphs are supported. Both the raw
tree and exhaustive reconstruction can be large.
"""
from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from typing import Generic, TypeVar

from ancestor_return_inverse import Graph

Color = TypeVar("Color")


@dataclass(frozen=True)
class MultiGraph(Generic[Color]):
    """Repeated neighbour indices specify multiplicity. Public labels are integers."""
    labels: tuple[Color, ...]
    neighbors: tuple[tuple[int, ...], ...]
    root: int = 0

    def __post_init__(self):
        weights = [Counter(row) for row in self.neighbors]
        Graph((0,) * len(self.labels), tuple(tuple(row) for row in weights), self.root)
        for v, row in enumerate(weights):
            if any(weights[w][v] != n for w, n in row.items()):
                raise ValueError("Both ends must agree on the edge multiplicity")


@dataclass(frozen=True, order=True)
class MultiTree(Generic[Color]):
    label: Color
    returns: tuple[int, ...]
    children: tuple[MultiTree[Color], ...]


def _at(graph, root):
    def visit(v, past):
        returns = []
        children = []
        for w, weight in Counter(graph.neighbors[v]).items():
            if w in past:
                depth = past.index(w)
                used = int(depth == len(past) - 1)
                returns.extend([depth] * (weight - used))
            else:
                child = visit(w, (*past, v))
                children.extend([child] * weight)
        return MultiTree(graph.labels[v], tuple(sorted(returns)), tuple(sorted(children)))

    return visit(root, ())


def path_tree(graph: MultiGraph[int]) -> MultiTree[int]:
    """Expand edge choices on vertex-simple paths. All atom IDs are discarded."""
    return _at(graph, graph.root)


def _peel(tree, entry):
    weight = int(entry) + tree.returns.count(0)
    return MultiTree((tree.label, weight), tuple(sorted(d - 1 for d in tree.returns if d)),
                     tuple(sorted(_peel(child, False) for child in tree.children)))


def _decode(tree):
    if tree.returns:
        raise ValueError("A root cannot have an ancestor return")
    labels = [tree.label]
    rows = [[]]
    remaining = Counter(_peel(t, True) for t in tree.children)
    while remaining:
        component = _decode(next(iter(remaining)))
        # A component of total boundary weight W contributes W entries. Its
        # submultiset includes exactly m observations for a contact of weight m.
        required = Counter()
        for v, (_, weight) in enumerate(component.labels):
            if weight:
                required[_at(component, v)] += weight
        if not required or not required <= remaining:
            raise ValueError("Inconsistent observations of a root-deleted component")
        copies = min(remaining[k] // n for k, n in required.items())
        for key, n in required.items():
            remaining[key] -= n * copies
            if not remaining[key]:
                del remaining[key]
        for _ in range(copies):
            offset = len(labels)
            labels.extend(z for z, _ in component.labels)
            rows.extend([offset + w for w in row] for row in component.neighbors)
            for v, (_, weight) in enumerate(component.labels):
                rows[0].extend([offset + v] * weight)
                rows[offset + v].extend([0] * weight)
    return MultiGraph(tuple(labels), tuple(tuple(row) for row in rows))


def _ordered(tree, depth):
    if any(type(d) is not int or d < 0 or d >= depth for d in tree.returns):
        raise ValueError("A return must point to an earlier vertex of the current path")
    return MultiTree(tree.label, tuple(sorted(tree.returns)),
                     tuple(sorted(_ordered(child, depth + 1) for child in tree.children)))


def reconstruct(tree: MultiTree[Color]) -> MultiGraph[Color]:
    """Recover a rooted multigraph, rejecting unrealizable observations."""
    tree = _ordered(tree, 0)
    graph = _decode(tree)
    if _at(graph, 0) != tree:
        raise ValueError("The observations cannot arise from one undirected multigraph")
    return graph


def reconstruct_port(child: MultiTree[int]) -> tuple[MultiGraph[int], tuple[int, ...]]:
    """Recover a component rooted at the entry and its external contact weights."""
    marked = reconstruct(_peel(_ordered(child, 1), True))
    graph = MultiGraph(tuple(z for z, _ in marked.labels), marked.neighbors)
    return graph, tuple(weight for _, weight in marked.labels)
