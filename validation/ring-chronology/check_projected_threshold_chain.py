"""All-atom threshold chains with one orthographic view.

Coordinates are integer numerators in pm / sqrt(3). The display plane uses
(x, y-z) with respective units pm / sqrt(3) and pm / sqrt(6). Depth is
(y+z) pm / sqrt(6). Exact tests need only Python. With --out, use RDKit
for separate 3D readbacks of rounded V3000 coordinates.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, pairwise, product
from math import sqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from diamond_geometry import add, neighbors, xyz

A, B, C, D = neighbors((0, 0, 0, 0))
LENGTHS = (153, 148, 147, 149)
PERIOD = (10, 602, 602)
VALENCE = {"C": 4, "O": 2, "N": 3, "Cl": 1, "F": 1, "H": 1}
CUTOFF = 225


def scale(k, point):
    return tuple(k * x for x in point)


def delta(p, q):
    return add(p, scale(-1, q))


def norm2(v):
    return sum(x * x for x in v)


def projection(v):
    x, y, z = v
    return x, y - z


def depth(v):
    return v[1] + v[2]


def cell(atom):
    # Core sites are four-tuples. Terminals use (i, element) for switches
    # and (parent lattice site, hydrogen direction, "H") for hydrogens.
    if len(atom) == 4:
        return atom[0] // 2
    if len(atom) == 3:
        return atom[0][0] // 2
    return atom[0]


def chain(n):
    """Two rails, P bridges on even columns and ether bridges at midpoints."""
    if n < 2:
        raise ValueError("need at least two switches")
    sites = {}
    rails = []
    steps = [scale(j, delta(A, B)) for j in range(2 * n - 1)]
    active = steps[::2]
    for p in active:
        sites[p] = "C"
    for axis, symbol in ((C, "N"), (D, "C")):
        rail = []
        for j, p in enumerate(steps):
            v = add(p, axis)
            sites[v] = symbol if j % 2 == 0 else "O"
            rail.append(v)
            if j < len(steps) - 1:
                mid = delta(v, B)
                sites[mid] = "C"
                rail.append(mid)
        rails.append(rail)
    for p in steps[:-1]:
        sites[add(delta(p, B), add(C, D))] = "O"
    graph = {v: set(neighbors(v)) & sites.keys() for v in sites}
    pos = {
        v: (xyz(tuple(x * l for x, l in zip(v, LENGTHS, strict=True))),) for v in sites
    }
    elements = sites.copy()

    def terminal(parent, atom, length, directions):
        graph[parent].add(atom)
        graph[atom] = {parent}
        elements[atom] = atom[-1]
        pos[atom] = tuple(
            add(pos[parent][0], scale(length, xyz(d))) for d in directions
        )

    for i, p in enumerate(active):
        terminal(p, (i, "Cl"), 176, (B, A))
        terminal(p, (i, "F"), 135, (A, B))
    for p, symbol in sites.items():
        if symbol == "O" or p in active:
            continue
        for q in neighbors(p):
            if q in sites or (symbol == "N" and delta(p, q) == D):
                continue
            d = delta(q, p)
            terminal(p, (p, d, "H"), 101 if symbol == "N" else 109, (d,))
    return graph, pos, elements, active, rails


def reachable(graph, start):
    queue = [start]
    seen = {start}
    for u in queue:
        for v in graph[u] - seen:
            seen.add(v)
            queue.append(v)
    return seen


def check_graph(graph, pos, elements, active, rails):
    n = len(active)
    assert Counter(elements.values()) == {
        "C": 6 * n - 4,
        "H": 5 * n,
        "Cl": n,
        "F": n,
        "N": n,
        "O": 4 * n - 4,
    }
    assert reachable(graph, active[0]) == set(graph)
    assert sum(map(len, graph.values())) // 2 - len(graph) + 1 == 3 * (n - 1)
    for u, row in graph.items():
        assert len(row) == VALENCE[elements[u]]
        if len(row) < 2:
            continue
        for bit in (0, 1):
            vectors = [
                delta(pos[v][bit if len(pos[v]) == 2 else 0], pos[u][0]) for v in row
            ]
            for p, q in combinations(vectors, 2):
                dot = sum(a * b for a, b in zip(p, q, strict=True))
                assert dot < 0 and 9 * dot**2 == norm2(p) * norm2(q)
    # Isolates after deleting flat bonds have no independent depth sign.
    heights = {v: depth(options[0]) for v, options in pos.items()}
    nonflat = {
        v: {u for u in row if heights[u] != heights[v]} for v, row in graph.items()
    }
    components = [
        set(rail) | {v for u in rail for v in nonflat[u] if elements[v] == "H"}
        for rail in rails
    ] + [{p, (i, "Cl"), (i, "F")} for i, p in enumerate(active)]
    for part in components:
        assert reachable(nonflat, next(iter(part))) == part
    assert set.union(*components) == {u for u, row in nonflat.items() if row}
    for rail in rails:
        for i, p in enumerate(active):
            assert rail[4 * i] in graph[p] and heights[rail[4 * i]] == heights[p]
        # A common nonzero increment between the two flat ties forces
        # agreement of the two rail signs after lifting.
        assert heights[rail[4]] - heights[rail[0]] == 1204


def cell_types(graph, pos, elements, n, templates):
    """Verify local motifs including all bonds to adjacent cells.

    The only cross-cell edges join consecutive rail segments. Each vertex
    has at most one external neighbour. A two-edge path with both endpoints
    in one or two adjacent cells cannot make an excursion outside them.
    """
    rows = [{} for _ in range(n)]
    for u, options in pos.items():
        k = cell(u)
        local = tuple(delta(p, scale(k, PERIOD)) for p in options)
        assert all(-352 <= depth(p) <= 898 for p in local)
        key = projection(local[0])
        assert all(projection(p) == key for p in local)
        assert key not in rows[k]
        adjacent = graph[u]
        assert sum(cell(v) != k for v in adjacent) <= 1
        assert all(abs(cell(v) - k) <= 1 for v in adjacent)
        rows[k][key] = (
            elements[u],
            local,
            frozenset(
                (cell(v) - k, delta(pos[v][0], scale(k, PERIOD))) for v in adjacent
            ),
        )
    kinds = "L" + "I" * (n - 2) + "R"
    for kind, rows_here in zip(kinds, rows, strict=True):
        assert len(rows_here) == {"L": 20, "I": 18, "R": 8}[kind]
        assert rows_here == templates.setdefault(kind, rows_here)
    assert len({projection(options[0]) for options in pos.values()}) == len(pos)
    return kinds


def contacts(graph, pos, n, kinds, certificates):
    # The signature records all nonlocal distances for each ordered type
    # of same-cell or adjacent-cell patch, including every bit choice.
    patches = {(i, j): {} for i in range(n) for j in (i, i + 1) if j < n}
    failures = set()
    minimum = None
    for a, b in combinations(graph, 2):
        u, v = (a, b) if cell(a) <= cell(b) else (b, a)
        i, j = cell(u), cell(v)
        if j - i >= 2 or v in graph[u] or graph[u] & graph[v]:
            continue

        def label(t):
            return projection(delta(pos[t][0], scale(cell(t), PERIOD)))

        if i == j and label(v) < label(u):
            u, v = v, u
        readings = {}
        for (x, p), (y, q) in product(enumerate(pos[u]), enumerate(pos[v])):
            d2 = norm2(delta(p, q))
            readings[x, y] = d2
            if d2 < 3 * CUTOFF**2:
                assert d2 == 125100
                failures.add((u, v, x, y))
            elif minimum is None or d2 < minimum:
                minimum = d2
        patches[i, j][label(u), label(v)] = readings
    assert failures == {((i, "Cl"), (i + 1, "Cl"), 1, 0) for i in range(n - 1)}
    assert minimum == 170323
    for (i, j), patch in patches.items():
        kind = kinds[i : j + 1]
        assert patch == certificates.setdefault(kind, patch)


def check_readings(pos, n):
    for i, j in combinations(range(n), 2):
        gap = j - i
        values = [
            norm2(delta(pos[i, "F"][x], pos[j, "Cl"][y]))
            for x, y in product((0, 1), repeat=2)
        ]
        assert values == [
            (10 * gap + 41) ** 2 + 2 * (602 * gap + s) ** 2
            for s in (-311, 41, -41, 311)
        ]
        # Test sqrt(b/3)-sqrt(a/3)>margin pm using only integers.
        for a, b in pairwise([values[0], values[1], values[3]]):
            margin = 218
            assert (
                b - a - 3 * margin**2 > 0
                and (b - a - 3 * margin**2) ** 2 > 12 * margin**2 * a
            )
        assert values[0] < values[2] < values[1] < values[3]


def verify():
    templates = {}
    certificates = {}
    sizes = [*range(2, 11), 27]
    for n in sizes:
        graph, pos, elements, active, rails = chain(n)
        check_graph(graph, pos, elements, active, rails)
        kinds = cell_types(graph, pos, elements, n, templates)
        contacts(graph, pos, n, kinds, certificates)
        check_readings(pos, n)
    assert set(certificates) == {"L", "I", "R", "LR", "LI", "II", "IR"}
    projected = set().union(*(set(t) for t in templates.values()))
    assert len({(x % 10, y) for x, y in projected}) == len(projected) == 20
    # Depth intervals alone separate all other cell pairs.
    assert (2 * 1204 - 352 - 898) ** 2 > 6 * CUTOFF**2
    # For m >= 1 and s >= -311, (10m+41)/(602m+s) <= 51/291.
    # The distance derivative in s is >= 2/sqrt(3*(2+(51/291)^2)).
    assert 10 * 291 < 602 * 51 and (10 + 41) * 291 == (602 - 311) * 51
    for shift_gap, pm in ((270, 218), (82, 66)):
        assert (2 * shift_gap * 291) ** 2 > 3 * pm**2 * (2 * 291**2 + 51**2)
    return {
        "sizes": sizes,
        "residue_points": len(projected),
        "patch_pairs": {k: len(v) for k, v in sorted(certificates.items())},
        "cutoff_pm": CUTOFF,
        "failing_three_d2": 125100,
        "minimum_passing_three_d2": 170323,
        "admissible_reading_gap_above_pm": 218,
        "full_reading_gap_above_pm": 66,
    }


def export(n, out):
    """Write every state, then reassign all active stereocentres from 3D."""
    from rdkit import Chem

    graph, pos, elements, active, _ = chain(n)
    mol = Chem.RWMol()
    indices = {v: mol.AddAtom(Chem.Atom(symbol)) for v, symbol in elements.items()}
    for u, row in graph.items():
        for v in sorted(row, key=indices.get):
            if indices[u] < indices[v]:
                mol.AddBond(indices[u], indices[v], Chem.BondType.SINGLE)
    Chem.SanitizeMol(mol)
    assert all(atom.GetNumImplicitHs() == 0 for atom in mol.GetAtoms())
    if n == 6:
        view = {
            "indexing": "Zero-based in the atom order of chain-6.sdf",
            "projection_units_pm": ["1/sqrt(3)", "1/sqrt(6)"],
            "active": [indices[p] for p in active],
            "atoms": [
                {
                    "element": elements[u],
                    "cell": cell(u),
                    "projection": projection(pos[u][0]),
                }
                for u in graph
            ],
            "bonds_pm": [
                [
                    indices[u],
                    indices[v],
                    round(sqrt(norm2(delta(pos[u][0], pos[v][0])) / 3)),
                ]
                for u, row in graph.items()
                for v in sorted(row, key=indices.get)
                if indices[u] < indices[v]
            ],
            "angle_cosine": "-1/3 at every vertex with two or more neighbours",
            "cutoff_pm": CUTOFF,
            "minimum_bond_distance_for_cutoff": 3,
        }
        (out / "projection-6.json").write_text(json.dumps(view, indent=2) + "\n")
    path = out / f"chain-{n}.sdf"
    with path.open("w") as stream:
        for word in product((0, 1), repeat=n):
            conf = Chem.Conformer(len(graph))
            for v, options in pos.items():
                p = options[0 if len(options) == 1 else word[cell(v)]]
                conf.SetAtomPosition(indices[v], scale(1 / (100 * sqrt(3)), p))
            mol.RemoveAllConformers()
            mol.AddConformer(conf)
            mol.SetProp("_Name", f"chain-{n} " + "".join(map(str, word)))
            block = Chem.MolToV3KMolBlock(mol, includeStereo=False)
            assert "CFG=" not in block
            stream.write(block + "$$$$\n")
    records = Chem.SDMolSupplier(str(path), removeHs=False)
    for word, record in zip(product((0, 1), repeat=n), records, strict=True):
        assert record is not None and record.GetConformer().Is3D()
        assert [a.GetSymbol() for a in record.GetAtoms()] == list(elements.values())
        Chem.RemoveStereochemistry(record)
        Chem.AssignStereochemistryFrom3D(record)
        Chem.AssignCIPLabels(record)
        labels = "".join(
            record.GetAtomWithIdx(indices[p]).GetProp("_CIPCode") for p in active
        )
        assert labels == "".join("RS"[bit] for bit in word)
    return len(records)


def replay_projection(path):
    """Start over from the file alone, without using lattice coordinates."""
    from projected_bond_lifts import lifts

    view = json.loads(path.read_text())
    atoms = view["atoms"]
    xy = [atom["projection"] for atom in atoms]
    active = view["active"]
    assert view["angle_cosine"] == "-1/3 at every vertex with two or more neighbours"
    assert view["minimum_bond_distance_for_cutoff"] == 3
    adjacent = [{} for _ in atoms]
    for i, j, length in view["bonds_pm"]:
        adjacent[i][j] = adjacent[j][i] = length

    def planar(i, j):
        return 2 * (xy[i][0] - xy[j][0]) ** 2 + (xy[i][1] - xy[j][1]) ** 2

    # The squared graph gives exact constraints on depth differences.
    # Use the general lift enumerator with the planar values subtracted out.
    edges = []
    for i, row in enumerate(adjacent):
        for j, x in row.items():
            if i < j:
                edges.append([i, j, 6 * x * x - planar(i, j)])
        for (j, x), (k, y) in combinations(row.items(), 2):
            edges.append([j, k, 6 * (x * x + y * y) + 4 * x * y - planar(j, k)])
    covered = {tuple(sorted((i, j))) for i, j, _ in edges}
    tests = [
        (i, j, 6 * view["cutoff_pm"] ** 2 - planar(i, j))
        for i, j in combinations(range(len(atoms)), 2)
        if (i, j) not in covered
    ]
    chlorines = [
        next(j for j in adjacent[p] if atoms[j]["element"] == "Cl") for p in active
    ]
    before = Counter()
    after = Counter()
    for heights in lifts([[0, 0] for _ in atoms], edges, anchor=active[0]):
        assert all(h.denominator == 1 for h in heights)
        z = list(map(int, heights))
        sense = z[active[-1]]
        assert sense != 0
        word = "".join(
            str(int((z[j] - z[p]) * sense > 0))
            for j, p in zip(chlorines, active, strict=True)
        )
        before[word] += 1
        if all((z[i] - z[j]) ** 2 >= floor for i, j, floor in tests):
            after[word] += 1
    n = len(active)
    assert before == {format(w, f"0{n}b"): 2 for w in range(1 << n)}
    assert after == {"0" * k + "1" * (n - k): 2 for k in range(n + 1)}
    return {"anchored": sum(before.values()), "survivors": dict(sorted(after.items()))}


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--out",
        type=Path,
        help="also export SDF and a labelled projection, using RDKit",
    )
    args = parser.parse_args()
    report = verify()
    if args.out:
        import rdkit

        args.out.mkdir(parents=True, exist_ok=True)
        report["rdkit"] = rdkit.__version__
        report["coordinate_readbacks"] = {n: export(n, args.out) for n in range(2, 7)}
        report["active_labels"] = {"0": "R", "1": "S"}
        report["reconstructed"] = replay_projection(args.out / "projection-6.json")
        (args.out / "report.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
