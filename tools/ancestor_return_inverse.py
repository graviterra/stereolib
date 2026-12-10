"""Invert a complete simple-path tree with exact ancestor depths on returns.

Graphs are finite, connected, undirected and simple, with integer vertex labels.
Depth zero is the construction root. An edge to the immediate parent is omitted.
The observation contains neither physical atom IDs nor cross-branch identifications.
Expanding all simple paths can be exponential; this is a reference inverse.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass


@dataclass(frozen=True)
class Graph:
    labels: tuple[int, ...]
    neighbors: tuple[tuple[int, ...], ...]
    root: int = 0

    def __post_init__(self):
        n = len(self.labels)
        if any(type(label) is not int for label in self.labels):
            raise ValueError("Expected integer vertex labels")
        if type(self.root) is not int or len(self.neighbors) != n or not 0 <= self.root < n:
            raise ValueError("A nonempty graph requires a valid root and one row per vertex")
        for v, row in enumerate(self.neighbors):
            if len(row) != len(set(row)) or v in row:
                raise ValueError("A simple graph cannot have loops or repeated neighbors")
            if any(type(w) is not int or not 0 <= w < n or v not in self.neighbors[w] for w in row):
                raise ValueError("Neighbor rows must describe undirected edges")
        seen = {self.root}
        todo = [self.root]
        while todo:
            for w in self.neighbors[todo.pop()]:
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
        if len(seen) != n:
            raise ValueError("The input graph must be connected")


@dataclass(frozen=True, order=True)
class PathTree:
    label: int
    returns: tuple[int, ...]
    children: tuple[PathTree, ...]


def _from_vertex(graph, root):
    def visit(v, path):
        returns = []
        children = []
        for w in graph.neighbors[v]:
            if path and w == path[-1]:
                continue
            if w in path:
                returns.append(path.index(w))
            else:
                children.append(visit(w, (*path, v)))
        return PathTree(graph.labels[v], tuple(sorted(returns)), tuple(sorted(children)))

    return visit(root, ())


def path_tree(graph: Graph) -> PathTree:
    """Generate the unordered rooted observation, in canonical sibling order."""
    return _from_vertex(graph, graph.root)


def _peel(tree, entry):
    # The first bond is omitted at the entry. Every other edge back to the
    # deleted root appears as a return to zero, wherever its endpoint occurs.
    contact = entry or 0 in tree.returns
    return PathTree(
        2 * tree.label + contact,
        tuple(sorted(d - 1 for d in tree.returns if d != 0)),
        tuple(sorted(_peel(child, False) for child in tree.children)),
    )


def _decode(tree):
    """Invert by root deletion, reducing the number of vertices at each descent.

    Each marked component contributes one observation per contact. If another
    component contributes any of those same rooted observations, induction
    identifies their entire marked graphs. Thus their contact multisets agree,
    and their number of copies is read by exact multiset subtraction.
    """
    if tree.returns:
        raise ValueError("A root cannot have ancestor returns")
    labels = [tree.label]
    neighbors = [[]]
    frontier = Counter(_peel(child, True) for child in tree.children)
    while frontier:
        # Recover the whole marked component from one entry. One copy accounts
        # for one frontier observation at each of its contacts with the root.
        component = _decode(next(iter(frontier)))
        contacts = [i for i, label in enumerate(component.labels) if label % 2]
        if not contacts or component.root not in contacts:
            raise ValueError("A root-deleted component must meet the root at its entry")
        required = Counter(_from_vertex(component, v) for v in contacts)
        if not required <= frontier:
            raise ValueError("Child observations disagree on a root-deleted component")
        copies = min(frontier[key] // n for key, n in required.items())
        for key, n in required.items():
            frontier[key] -= copies * n
            if not frontier[key]:
                del frontier[key]
        for _ in range(copies):
            offset = len(labels)
            labels.extend(label // 2 for label in component.labels)
            neighbors.extend([offset + w for w in row] for row in component.neighbors)
            for v in contacts:
                neighbors[0].append(offset + v)
                neighbors[offset + v].append(0)
    return Graph(tuple(labels), tuple(tuple(row) for row in neighbors))


def _ordered(tree, depth):
    if type(tree.label) is not int:
        raise ValueError("Expected an integer vertex label")
    if (any(type(d) is not int or d < 0 or d >= depth-1 for d in tree.returns)
            or len(set(tree.returns)) != len(tree.returns)):
        raise ValueError("A return must identify a distinct, non-parent ancestor")
    return PathTree(tree.label, tuple(sorted(tree.returns)),
                    tuple(sorted(_ordered(child, depth+1) for child in tree.children)))


def reconstruct(tree: PathTree) -> Graph:
    """Return a graph rooted at vertex 0, or reject an unrealizable observation."""
    tree = _ordered(tree, 0)
    graph = _decode(tree)
    if path_tree(graph) != tree:
        raise ValueError("The observation is not an ancestor-return tree of a simple graph")
    return graph


def reconstruct_port(child: PathTree) -> tuple[Graph, frozenset[int]]:
    """Recover one root-deleted component, rooted at the entry, and its contacts.

    The argument is one child from a full construction, with its absolute return
    depths. The returned integer labels have their original values.
    """
    marked = reconstruct(_peel(_ordered(child, 1), True))
    graph = Graph(tuple(label // 2 for label in marked.labels), marked.neighbors)
    return graph, frozenset(i for i, label in enumerate(marked.labels) if label % 2)
