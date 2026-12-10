"""Recover integer bond weights with no atom IDs in the auxiliary observation.

An independent encoder tracks physical edge IDs. A separate vertex-bijection
search checks the decoder's full weighted adjacency and external contact vector.
Only the standard library is required.
"""
from collections import Counter
from itertools import combinations, permutations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from multibond_return_inverse import MultiGraph, MultiTree, path_tree, reconstruct, reconstruct_port


def graph(labels, bonds, root=0):
    rows = [[] for _ in labels]
    for i, j, order in bonds:
        rows[i].extend([j] * order)
        rows[j].extend([i] * order)
    return MultiGraph(tuple(labels), tuple(tuple(row) for row in rows), root)


def physical_expansion(g):
    incident = [[] for _ in g.labels]
    for v, row in enumerate(g.neighbors):
        for w, n in Counter(row).items():
            if v < w:
                for i in range(n):
                    edge = (v, w, i)
                    incident[v].append((edge, w))
                    incident[w].append((edge, v))

    def visit(v, path, entering):
        returns, children = [], []
        for edge, w in incident[v]:
            if edge == entering:
                continue
            if w in path:
                returns.append(path.index(w))
            else:
                children.append(visit(w, (*path, v), edge))
        return MultiTree(g.labels[v], tuple(sorted(returns)), tuple(sorted(children)))

    ports = [(w, visit(w, (g.root,), edge)) for edge, w in incident[g.root]]
    tree = MultiTree(g.labels[g.root], (), tuple(sorted(child for _, child in ports)))
    return tree, ports


def corresponds(decoded, source, vertices, entry, contacts=None, expected=None):
    if len(decoded.labels) != len(vertices):
        return False
    contacts = contacts or (0,) * len(decoded.labels)
    expected = expected or Counter()
    target = set(vertices)
    observed = [Counter(row) for row in decoded.neighbors]
    original = {v: Counter(w for w in source.neighbors[v] if w in target) for v in target}
    options = []
    for i, row in enumerate(observed):
        options.append([v for v in target if (i == decoded.root) == (v == entry)
                        and source.labels[v] == decoded.labels[i] and expected[v] == contacts[i]
                        and sorted(row.values()) == sorted(original[v].values())])
    order = sorted(range(len(options)), key=lambda i: (len(options[i]), -len(observed[i])))
    image = {}
    used = set()

    def extend(k):
        if k == len(order):
            return True
        i = order[k]
        for v in options[i]:
            if v in used or any(original[v][w] != observed[i][j] for j, w in image.items()):
                continue
            used.add(v)
            image[i] = v
            if extend(k + 1):
                return True
            used.remove(v)
            del image[i]
        return False

    return extend(0)


def verify(g):
    tree, ports = physical_expansion(g)
    assert tree == path_tree(g)
    assert corresponds(reconstruct(tree), g, range(len(g.labels)), g.root)
    for v, child in dict(ports).items():
        seen = {v}
        todo = [v]
        while todo:
            unseen = set(g.neighbors[todo.pop()]) - seen - {g.root}
            seen.update(unseen)
            todo.extend(unseen)
        decoded, contact = reconstruct_port(child)
        assert corresponds(decoded, g, seen, v, contact, Counter(g.neighbors[g.root]))
    return tree


def four_vertex_census():
    pairs = list(combinations(range(4), 2))
    remaining = set(product(range(3), repeat=6))
    graphs = roots = 0
    while remaining:
        weights = min(remaining)
        orbit = {tuple(weights[pairs.index(tuple(sorted((p[a], p[b]))))] for a, b in pairs)
                 for p in permutations(range(4))}
        remaining -= orbit
        bonds = [(a, b, m) for (a, b), m in zip(pairs, weights) if m]
        visited = {0}
        for _ in range(3):
            for a, b, _ in bonds:
                if a in visited or b in visited:
                    visited.update((a, b))
        if len(visited) < 4:
            continue
        graphs += 1
        for r in range(4):
            verify(graph([6] * 4, bonds, r))
            roots += 1
    return graphs, roots


def dimethyl_tetraene(phase):
    # Two methyl branches at fixed rim vertices 0 and 3 of cyclooctatetraene.
    # Swapping double and single edges in this labelled graph changes the
    # conventional locants of the second methyl from 4 to 6.
    bonds = [(i, (i + 1) % 8, 1 + int(i % 2 == phase)) for i in range(8)]
    bonds.extend([(0, 8, 1), (3, 9, 1)])
    labels = [6] * 10
    for i in range(10):
        count = sum(m for a, b, m in bonds if i in (a, b))
        for _ in range(4 - count):
            bonds.append((i, len(labels), 1))
            labels.append(1)
    return graph(labels, bonds, 8)


def main():
    graphs, roots = four_vertex_census()
    assert (graphs, roots) == (53, 212)
    print(f"Four-vertex multigraphs, weights 0/1/2: {graphs} connected types, {roots} rooted checks.")
    left, right = map(dimethyl_tetraene, range(2))
    assert Counter(left.labels) == Counter(right.labels) == {6: 10, 1: 12}
    assert not corresponds(left, right, range(len(right.labels)), right.root)
    assert verify(left) != verify(right)
    for order in (1, 2, 3):
        hs = 4 - order
        bonds = [(0, 1, order)] + [(c, 2 + hs * c + i, 1) for c in (0, 1) for i in range(hs)]
        verify(graph([6, 6] + [1] * (2 * hs), bonds))
    weights = [(0, 1, 2), (1, 2, 3), (2, 0, 1), (0, 3, 2), (3, 4, 3), (4, 0, 1)]
    for root in range(5):
        verify(graph([6, 7, 8, 7, 8], weights, root))
    assert verify(graph([17], [])) == MultiTree(17, (), ())
    for invalid in (False, 0.0):
        try:
            reconstruct_port(MultiTree(7, (invalid,), ()))
        except ValueError:
            pass
        else:
            raise AssertionError("Accepted a non-integral return depth")
    # A lone real entry with one parent return claims a second parallel edge,
    # which must have supplied a second identical real entry at the root.
    try:
        reconstruct(MultiTree(6, (), (MultiTree(7, (0,), ()),)))
    except ValueError:
        pass
    else:
        raise AssertionError("Accepted a missing parallel entry")
    print("Both explicit-H dimethylcyclooctatetraene bond placements recovered.")
    print("Triple bonds, repeated unequal-weight contacts and malformed entries checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
