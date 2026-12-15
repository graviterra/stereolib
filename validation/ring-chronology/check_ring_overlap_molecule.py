"""Replay three overlapping projected rings and their common 3D lifts.

The fixed registration has two planar 1,3,5-substituted benzene caps. Each
path joins the left cap to the right cap. Coordinates and squared lengths
are exact integers in units of 10^-5 angstrom and its square. No signed
depths or descriptors are given to the lift search. RDKit independently
reads E/Z from the resulting coordinates, without a force-field model.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, product
from math import acos, degrees, dist, isqrt, sqrt
from pathlib import Path

SCALE = 100_000
# Integer approximations to the unit hexagonal directions, scaled by 1000.
DIRECTIONS = ((1000, 0), (500, 866), (-500, 866), (-1000, 0), (-500, -866), (500, -866))


def step(xy, direction, length):
    x, y = xy
    dx, dy = DIRECTIONS[direction]
    return x + dx * length, y + dy * length


def squared(a, b):
    return sum((x - y) ** 2 for x, y in zip(a, b, strict=True))


def projection():
    xy = [
        step((x, 0), direction, 140)
        for x in (-140_000, 1_488_000)
        for direction in range(6)
    ]
    bonds, paths = [], []

    def connect(i, j, order, depth=0):
        bonds.append([i, j, order, squared(xy[i], xy[j]) + (1000 * depth) ** 2])

    for start in (0, 6):
        for i in range(6):
            connect(start + i, start + (i + 1) % 6, 1 + i % 2)
    # Reflect each half-path around a central horizontal single bond.
    for start, end, flat, left, cores, depths in (
        (0, 9, 156, [0, 1, 0, 5], {2}, [128, 128]),
        (2, 7, 150, [2, 1, 0, 1, 0, 1, 0, 1], {4}, [130, 130]),
        (4, 11, 150, [4, 5, 0, 5, 0, 5, 0, 5], {3, 5}, [129, 129, 129, 131]),
    ):
        path = [start]
        directions = left + [0] + [-d % 6 for d in reversed(left)]
        rises = iter(depths)
        for i, d in enumerate(directions):
            segments = [(flat, 1, 0)]
            if min(i, len(directions) - 1 - i) in cores:
                h = next(rises)
                segments = [(75, 1, h), (134, 2, 0), (75, 1, h)]
            for length, order, depth in segments:
                pt = step(xy[path[-1]], d, length)
                j = len(xy)
                if pt == xy[end]:
                    j = end
                else:
                    xy.append(pt)
                connect(path[-1], j, order, depth)
                path.append(j)
        assert path[-1] == end and next(rises, None) is None
        paths.append(path)
    return {
        "units_per_angstrom": SCALE,
        "atoms": "carbon",
        "xy": xy,
        "bond_columns": ["i", "j", "order", "length_squared"],
        "bonds": bonds,
        "paths": paths,
    }


def area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def disjoint(a, b, c, d):
    if area(a, b, c) * area(a, b, d) > 0 or area(c, d, a) * area(c, d, b) > 0:
        return True
    return any(
        max(a[i], b[i]) < min(c[i], d[i]) or max(c[i], d[i]) < min(a[i], b[i])
        for i in (0, 1)
    )


def check_projection(data):
    xy, bonds = data["xy"], data["bonds"]
    assert len(set(map(tuple, xy))) == len(xy) == 68 and len(bonds) == 71
    for (i, j, *_), (k, l, *_) in combinations(bonds, 2):
        shared = {i, j} & {k, l}
        if not shared:
            assert disjoint(xy[i], xy[j], xy[k], xy[l])
        else:
            assert len(shared) == 1
            p = shared.pop()
            a, b = sorted({i, j, k, l} - {p})
            if area(xy[p], xy[a], xy[b]) == 0:
                assert squared(xy[a], xy[b]) > squared(xy[a], xy[p]) + squared(
                    xy[p], xy[b]
                )

    jumps, orders = {}, {}
    for i, j, order, length in bonds:
        delta = length - squared(xy[i], xy[j])
        jumps[i, j] = isqrt(delta)
        assert jumps[i, j] ** 2 == delta
        if i < 12 and j < 12:
            assert jumps[i, j] == 0
        orders[i, j] = order

    cores = []
    for path in data["paths"]:
        sites = []
        for n, (i, j) in enumerate(pairwise(path)):
            if orders[i, j] == 2:
                l, r = path[n - 1], path[n + 2]
                assert jumps[l, i] == jumps[j, r] > 0 and jumps[i, j] == 0
                assert area(xy[l], xy[i], xy[j]) == area(xy[i], xy[j], xy[r]) == 0
                assert xy[l][0] < xy[i][0] < xy[j][0] < xy[r][0]
                sites.append((l, i, j, r))
        cores.append(sites)
    assert [len(sites) for sites in cores] == [2, 2, 4]
    assert sum(bool(z) for z in jumps.values()) == 16
    return jumps, cores


def lifts(paths, jumps):
    """Try every joint signing of the nonflat bond increments."""
    edges = [list(pairwise(path)) for path in paths]
    slopes = [[jumps[e] for e in route if jumps[e]] for route in edges]
    for signs in product((-1, 1), repeat=sum(map(len, slopes))):
        it = iter(signs)
        totals = [sum(next(it) * dz for dz in route) for route in slopes]
        if len(set(totals)) != 1:
            continue
        z = {i: 0 if i < 6 else totals[0] for i in range(12)}
        it = iter(signs)
        for route in edges:
            for e in route:
                i, j = e
                h = z[i] + jumps[e] * (next(it) if jumps[e] else 0)
                stored = z.setdefault(j, h)
                assert stored == h
        yield z


def error_thresholds(cores, jumps, words):
    """First admissible uniform depth errors, up to 0.015 angstrom.

    A fixed E contributes either signed double rise, Z contributes zero.
    On a path the attainable displacement is an interval around that sum.
    Its radius in units of the tolerance is two per core for independent
    shoulder errors, or two per E if both shoulders must stay matched.
    """
    options = []
    for route in cores:
        heights = [jumps[l, a] for l, a, _, _ in route]
        terms = []
        for signs in product((-1, 0, 1), repeat=len(heights)):
            word = "".join("E" if s else "Z" for s in signs)
            dz = sum(2 * s * h for s, h in zip(signs, heights, strict=True))
            terms.append((word, dz))
        options.append(terms)
    histograms = {}
    for mode in ("independent", "matched"):
        onset = {}
        for routes in product(*options):
            word = "".join(w for w, _ in routes)
            required = Fraction(0)
            for (u, a), (v, b) in combinations(routes, 2):
                if a == b:
                    continue
                n = len(u + v) if mode == "independent" else (u + v).count("E")
                required = max(required, Fraction(abs(a - b), 2 * n * SCALE))
            onset[word] = min(required, onset.get(word, required))
        assert len(onset) == 256
        assert {w for w, t in onset.items() if t == 0} == set(words)
        first = min(t for t in onset.values() if t)
        assert first == onset["EEEEEEEE"] == Fraction(1, 300)
        small = Counter(t for t in onset.values() if t <= Fraction(3, 200))
        assert small[first] == (1 if mode == "matched" else 16)
        assert sum(small.values()) == 64
        histograms[mode] = {str(t): n for t, n in small.items()}
    return histograms


def read_3d(data, sites, z):
    from rdkit import Chem
    from rdkit.Chem import rdCIPLabeler, rdMolDescriptors, rdMolTransforms

    graph = Chem.RWMol()
    ids = {atom: graph.AddAtom(Chem.Atom(6)) for atom in sorted(z)}
    xyz = {i: (*data["xy"][i], z[i]) for i in ids}
    conf = Chem.Conformer(len(ids))
    conf.Set3D(True)
    for i, point in xyz.items():
        conf.SetAtomPosition(ids[i], tuple(v / SCALE for v in point))
    for i, j, order, length in data["bonds"]:
        if i in ids and j in ids:
            assert squared(xyz[i], xyz[j]) == length
            bond = Chem.BondType.DOUBLE if order == 2 else Chem.BondType.SINGLE
            graph.AddBond(ids[i], ids[j], bond)
    Chem.SanitizeMol(graph)
    graph.AddConformer(conf)
    params = Chem.MolWriterParams()
    params.includeStereo = False
    params.kekulize = False  # Keep both benzene caps aromatic in each reader.
    params.forceV3000 = True
    params.precision = 8
    # Remove any explicit unknown stereo flags before reading the 3D geometry.
    text = Chem.MolToMolBlock(graph, params).replace(" CFG=2", "")
    assert "CFG=" not in text
    mol = Chem.MolFromMolBlock(text, removeHs=False)
    assert mol is not None and mol.GetNumAtoms() == len(z)
    if len(z) == 68:
        assert rdMolDescriptors.CalcMolFormula(mol) == "C68H102"
    for i, idx in ids.items():
        p = mol.GetConformer().GetAtomPosition(idx)
        assert dist(p, [v / SCALE for v in xyz[i]]) < 1e-10
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    letters = []
    for l, a, b, r in sites:
        code = mol.GetBondBetweenAtoms(ids[a], ids[b]).GetProp("_CIPCode")
        phi = rdMolTransforms.GetDihedralDeg(
            mol.GetConformer(), ids[l], ids[a], ids[b], ids[r]
        )
        assert abs(abs(phi) - {"E": 180, "Z": 0}[code]) < 1e-8
        assert code == ("E" if (z[l] - z[a]) * (z[r] - z[b]) < 0 else "Z")
        letters.append(code)
    return "".join(letters), text


def remote_pairs(data):
    """Exclude graph neighbors nearer than six bonds. Use integer distances."""
    n = len(data["xy"])
    adj = [set() for _ in range(n)]
    for i, j, *_ in data["bonds"]:
        adj[i].add(j)
        adj[j].add(i)
    for i in range(n):
        visited = {i}
        for _ in range(5):
            visited = visited.union(*(adj[v] for v in visited))
        for j in range(i + 1, n):
            if j not in visited:
                yield squared(data["xy"][i], data["xy"][j]), i, j


def run(folder):
    raw = json.dumps(projection(), indent=2) + "\n"
    data = json.loads(raw)
    jumps, cores = check_projection(data)
    slopes = [(i, j, ll) for i, j, _, ll in data["bonds"] if jumps[i, j]]
    lengths = [sqrt(ll) / SCALE for i, j, ll in slopes]
    angles = [
        degrees(acos(-sqrt(squared(data["xy"][i], data["xy"][j]) / ll)))
        for i, j, ll in slopes
    ]
    summary, sdf = {}, []
    remote = sorted(remote_pairs(data))
    separation = Counter()
    surviving = Counter()
    for tag in ("AB", "AC", "BC", "ABC"):
        indices = ["ABC".index(k) for k in tag]
        paths = [data["paths"][i] for i in indices]
        sites = [site for i in indices for site in cores[i]]
        counts = Counter()
        for z in lifts(paths, jumps):
            word, block = read_3d(data, sites, z)
            if tag == "ABC":
                closest = None
                for xy2, i, j in remote:
                    if closest is not None and xy2 >= closest:
                        break
                    d2 = xy2 + (z[i] - z[j]) ** 2
                    if closest is None or d2 < closest:
                        closest = d2
                separation[closest] += 1
                if closest >= 382000**2:
                    surviving[word] += 1
                assert (
                    squared(data["xy"][1], data["xy"][26]) + (z[1] - z[26]) ** 2
                    == 67596040000
                )
            if not counts[word] and (tag == "ABC" or "Z" not in word):
                sdf.append(f"{tag}-{word}" + block[block.index("\n") :] + "$$$$\n")
            counts[word] += 1
        summary[tag] = dict(counts)
    local = [
        w
        for w in map("".join, product("EZ", repeat=8))
        if w[:4] in summary["AB"]
        and w[:2] + w[4:] in summary["AC"]
        and w[2:] in summary["BC"]
    ]
    words = summary.pop("ABC")
    assert set(local) == set(words) | {"EEEEEEEE"}
    assert set(words) == {
        a + b + c + "Z"
        for a, b, c in product(("EE", "ZZ"), ("EE", "ZZ"), ("ZZZ", "EEZ", "EZE", "ZEE"))
    }
    assert "EEEEEEEE" not in words and len(words) == 16 and sum(words.values()) == 1440
    assert separation == {145483712336: 960, 146924451136: 480}
    assert surviving == {w: n for w, n in words.items() if w[2:4] == "EE"}
    assert len(sdf) == len(words) + 3
    if folder:
        folder.mkdir(parents=True, exist_ok=True)
        (folder / "projection.json").write_text(raw, encoding="ascii")
        (folder / "lifts.sdf").write_text("".join(sdf), encoding="ascii")
    return {
        "words": words,
        "new_words_by_error_through_0.015_angstrom": error_thresholds(
            cores, jumps, words
        ),
        "remote_min_squared_counts": dict(separation),
        "remote_cutoff_382": dict(surviving),
        "pair_words": summary,
        "locally_feasible": len(local),
        "total_lifts": sum(words.values()),
        "shoulder_lengths_angstrom": [round(f(lengths), 6) for f in (min, max)],
        "alkene_angles_degrees": [round(f(angles), 6) for f in (min, max)],
        "readbacks": sum(sum(c.values()) for c in summary.values())
        + sum(words.values()),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("replay requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    print(json.dumps(run(parser.parse_args().export), indent=2, sort_keys=True))
