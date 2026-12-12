"""Validate exterior path lengths and multiplicities using independently expanded CIP trees."""

from collections import Counter, defaultdict
from itertools import zip_longest

from rdkit import Chem, rdBase

from check_alkene_pairing_search import census, graph_mol
from alkene_occurrence_priority import retained_tree
from fresh_alkene_assignment import _return_routes


def graph(mol):
    z = [a.GetAtomicNum() for a in mol.GetAtoms()]
    adj = [tuple(b.GetIdx() for b in a.GetNeighbors()) for a in mol.GetAtoms()]
    extra = {}
    for b in mol.GetBonds():
        a, c = b.GetBeginAtomIdx(), b.GetEndAtomIdx()
        if b.GetBondTypeAsDouble() == 2:
            extra[a, c] = extra[c, a] = 1
    assert extra == {(0, 1): 1, (1, 0): 1}
    return z, adj, extra


def arm(view, focus, port, target, entered, z):
    atoms, tree, real, *_ = view
    start, = (n for n in tree[focus] if real[n] and atoms[n] == port)
    layers = []
    arrivals = defaultdict(Counter)
    todo = [(focus, start, 1)]
    while todo:
        parent, node, depth = todo.pop()
        if depth > len(layers):
            layers.append(Counter())
        layers[depth - 1][z[atoms[node]]] += 1
        if atoms[node] == target and real[node] != entered:
            arrivals[atoms[parent]][depth] += 1
        todo.extend((node, child, depth + 1) for child in tree[node] if child != parent)
    def pruned_tree(prev, current):
        # Fresh and entered must agree as complete charge trees once the
        # fresh partner occurrences are made terminal. Keep sibling multiplicity.
        children = () if not entered and atoms[current] == target else tuple(sorted(
            pruned_tree(current, i) for i in tree[current] if i != prev))
        return z[atoms[current]], children

    return layers, arrivals, pruned_tree(focus, start)


def check_end(z, adj, extra, u, v, left, right, matrix, summary):
    views = [retained_tree(root, z, adj, extra, [0] * len(z), {}, 100_000, ValueError)
             for root in (u, v)]
    atoms, tree, real, *_ = views[1]
    entered_focus, = (i for i in tree[0] if real[i] and atoms[i] == u)
    for port, row in zip(left, matrix, strict=True):
        fresh, arrivals, pruned = arm(views[0], 0, port, v, False, z)
        entered, copies, entire = arm(views[1], entered_focus, port, v, True, z)
        assert pruned == entire
        assert set(arrivals) == set(copies) <= set(right)
        # Every fresh simple path to v has a terminal return copy on the same
        # path in the entered tree. Later re-visits to v are absent from fresh's
        # real arrivals. Inspect each physical final carrier separately.
        assert arrivals == copies
        for w, cell in zip(right, row, strict=True):
            times = arrivals.get(w, {})
            earliest = min(times, default=None)
            assert cell == {"bonds": earliest, "paths": times.get(earliest, 0)}
            summary["matrix_cells"] += 1
            if earliest is not None:
                summary["connected_cells"] += 1
                summary["shortest_paths_in_cells"] += cell["paths"]
                summary["multi_path_cells"] += cell["paths"] > 1
                summary["shared_carrier_cells"] += port == w
        differences = [(i, a, b) for i, (a, b) in
                       enumerate(zip_longest(fresh, entered, fillvalue=Counter()), 1) if a != b]
        first = min((c["bonds"] for c in row if c["paths"]), default=None)
        summary["directed_ports"] += 1
        if first is None:
            assert not differences
            summary["identical_ports"] += 1
            continue
        i, a, b = differences[0]
        assert i == first + 1
        expected = Counter()
        for j, cell in enumerate(row):
            if cell["bonds"] == first:
                paths = cell["paths"]
                # Reached v by right[j]. Its remaining exterior carrier is real.
                # The target C=C supplies one return and one multiple-bond copy of u.
                expected[z[u]] += 2 * paths
                expected[z[right[1 - j]]] += paths
        assert all(a[key] - b[key] == expected[key] for key in a.keys() | b.keys() | expected.keys())
        assert expected.total() == 3 * sum(c["paths"] for c in row if c["bonds"] == first)
        summary["changed_ports"] += 1
        summary["earliest_added_children"] += expected.total()


def evaluate(mol, summary):
    z, adj, extra = graph(mol)
    left = tuple(a for a in adj[0] if a != 1)
    right = tuple(a for a in adj[1] if a != 0)
    assert len(left) == len(right) == 2
    matrix = _return_routes(adj, 0, 1, left, right)
    reverse = _return_routes(adj, 1, 0, right, left)
    assert all(matrix[i][j] == reverse[j][i] for i in range(2) for j in range(2))
    check_end(z, adj, extra, 0, 1, left, right, matrix, summary)
    check_end(z, adj, extra, 1, 0, right, left, reverse, summary)
    summary["skeletons"] += 1
    return matrix


def diamonds(count):
    # Two single-bond two-edge routes through each diamond, meeting at
    # quaternary spiro carbons. Distinct diamonds have disjoint choice atoms.
    current = 2
    edges = [(0, current)]
    for _ in range(count):
        top, bottom, following = current + 1, current + 2, current + 3
        edges.extend(((current, top), (current, bottom), (top, following), (bottom, following)))
        current = following
    edges.append((current, 1))
    # Only valence and adjacency enter this check. Avoid enumerating ring
    # families on a graph deliberately chosen to have exponentially many cycles.
    mol = Chem.RWMol()
    for _ in range(current + 1):
        mol.AddAtom(Chem.Atom(6))
    mol.AddBond(0, 1, Chem.BondType.DOUBLE)
    for u, v in edges:
        mol.AddBond(u, v, Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol, sanitizeOps=Chem.SanitizeFlags.SANITIZE_PROPERTIES)
    _, adj, _ = graph(Chem.AddHs(mol))
    left = [a for a in adj[0] if a != 1]
    right = [a for a in adj[1] if a != 0]
    matrix = _return_routes(adj, 0, 1, left, right)
    assert matrix == [[{"bonds": 2 * count + 2, "paths": 2 ** count}, {"bonds": None, "paths": 0}],
                      [{"bonds": None, "paths": 0}, {"bonds": None, "paths": 0}]]
    print(f"{count} diamonds on {current + 1} carbons give {2**count} "
          f"shortest exterior routes of length {2 * count + 2}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    print(f"RDKit {rdBase.rdkitVersion}")
    summary = Counter()
    census(lambda mol: evaluate(mol, summary))
    assert summary["skeletons"] == 226 and summary["directed_ports"] == 904
    assert summary["matrix_cells"] == 1808 and summary["multi_path_cells"] > 0
    print(dict(sorted(summary.items())))
    bridge = graph_mol(6, [(2, 0), (3, 0), (1, 4), (1, 5)])
    empty = {"bonds": None, "paths": 0}
    assert evaluate(bridge, Counter()) == [[empty, empty], [empty, empty]]
    diamonds(100)
