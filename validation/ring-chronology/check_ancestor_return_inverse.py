"""Reconstruct each rooted graph and port in the connected six-vertex census.

An independent breadth-first expansion supplies trees with their physical IDs
removed. Permutations certify actual rooted, coloured graph isomorphisms to the
source constitution and the correct set of external-root contacts at each port.
Requires only the Python standard library.
"""

import csv
from itertools import permutations
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from ancestor_return_inverse import Graph, PathTree, path_tree, reconstruct, reconstruct_port


def source_graph(labels, edges, root=0):
    neighbors = [[] for _ in labels]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    return Graph(tuple(labels), tuple(tuple(row) for row in neighbors), root)


def expand(graph):
    paths = [(graph.root,)]
    successors = {}
    closures = {}
    for p in paths:
        row = set(graph.neighbors[p[-1]])
        successors[p] = [(*p, w) for w in sorted(row.difference(p), reverse=True)]
        paths.extend(successors[p])
        closures[p] = tuple(i for i, w in enumerate(p[:-2]) if w in row)
    nodes = {}
    for p in reversed(paths):
        nodes[p] = PathTree(graph.labels[p[-1]], closures[p],
                            tuple(sorted(nodes[q] for q in successors[p])))
    return nodes[(graph.root,)], {w: nodes[(graph.root, w)] for w in graph.neighbors[graph.root]}


def check_mapping(decoded, source, original_vertices, entry, contacts=(), original_contacts=()):
    assert len(decoded.labels) == len(original_vertices) and decoded.root == 0
    targets = set(original_vertices)
    source_rows = {i: targets.intersection(source.neighbors[i]) for i in targets}
    for rest in permutations(sorted(targets - {entry})):
        image = (entry, *rest)
        if {image[i] for i in contacts} != set(original_contacts):
            continue
        if any(decoded.labels[i] != source.labels[j] for i, j in enumerate(image)):
            continue
        if all({image[k] for k in decoded.neighbors[i]} == source_rows[j]
               for i, j in enumerate(image)):
            return
    raise AssertionError(("No physical vertex correspondence", decoded, source, entry))


def check_graph(graph):
    tree, children = expand(graph)
    assert path_tree(graph) == tree
    check_mapping(reconstruct(tree), graph, range(len(graph.labels)), graph.root)
    for entry, child in children.items():
        reached = {entry}
        pending = [entry]
        while pending:
            for w in graph.neighbors[pending.pop()]:
                if w != graph.root and w not in reached:
                    reached.add(w)
                    pending.append(w)
        decoded, contacts = reconstruct_port(child)
        check_mapping(decoded, graph, reached, entry, contacts,
                      reached.intersection(graph.neighbors[graph.root]))
    return len(children)


def check_invalid():
    def rejected(fn, observation):
        try:
            fn(observation)
        except ValueError:
            return
        raise AssertionError("An impossible return observation was accepted")

    end = PathTree(6, (0,), ())
    # One apparent route around a triangle, with its reverse entry missing.
    entry = PathTree(6, (), (end,))
    rejected(reconstruct, PathTree(6, (), (entry,)))
    rejected(reconstruct_port, end)  # A first occurrence never returns to its parent.
    rejected(reconstruct_port, PathTree(6, (), (PathTree(6, (0, 0), ()),)))
    for invalid in (False, 0.0):
        rejected(reconstruct, PathTree(invalid, (), ()))
        rejected(reconstruct_port, PathTree(6, (), (PathTree(6, (invalid,), ()),)))


def check_port_orbit():
    # Three CH contacts of a central CH, joined round the rim by CH--NH--O--CH.
    # Attached hydrogens are determined by the valences. On this heavy graph
    # each colour-preserving contact permutation forces the images of N and O.
    edges = []
    for i in range(3):
        edges.extend([(0, 1 + i), (1 + i, 4 + i), (4 + i, 7 + i),
                      (7 + i, 1 + (i + 1) % 3)])
    graph = source_graph([6] * 4 + [7] * 3 + [8] * 3, edges)
    _, children = expand(graph)
    assert len(set(children.values())) == 1
    bonds = {frozenset(e) for e in edges}
    actions = []
    for p in permutations(range(3)):
        image = [0] + [offset + v for offset in (1, 4, 7) for v in p]
        if all(frozenset((image[i], image[j])) in bonds for i, j in edges):
            actions.append(p)
    assert actions == [(0, 1, 2), (1, 2, 0), (2, 0, 1)]


def main():
    check_invalid()
    check_port_orbit()
    roots = ports = graphs = 0
    with (ROOT / "docs/papers/data/six-vertex-motion/census.tsv").open() as source:
        for row in csv.DictReader(source, delimiter="\t"):
            if row["connected"] != "1":
                continue
            code = row["graph6"]
            assert len(code) == 4 and code.startswith("E")
            bits = "".join(f"{ord(c) - 63:06b}" for c in code[1:])
            pairs = [(i, j) for j in range(6) for i in range(j)]
            edges = [edge for b, edge in zip(bits, pairs) if b == "1"]
            assert len(edges) == int(row["edges"])
            for r in range(6):
                ports += check_graph(source_graph([6] * 6, edges, r))
                roots += 1
            graphs += 1
    assert graphs == 112 and roots == 672
    print(f"Six-vertex census: {graphs} connected skeletons, {roots} roots, {ports} ports.")

    # Two identical two-contact components plus a single-contact component at root 0.
    repeated = source_graph([6, 6, 8, 6, 8, 9],
                            [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0), (0, 5)])
    # Unequal internal routes, repeated labels, and negative integer colours.
    bridged = source_graph([-1, 7, 6, 6, 6, 8, 8],
                           [(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (4, 0),
                            (1, 5), (5, 6), (6, 0)])
    extra = [source_graph([1], []), repeated, bridged]
    extra_roots = extra_ports = 0
    for graph in extra:
        for r in range(len(graph.labels)):
            extra_ports += check_graph(Graph(graph.labels, graph.neighbors, r))
            extra_roots += 1
    print(f"Coloured controls: {extra_roots} roots, {extra_ports} ports.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
