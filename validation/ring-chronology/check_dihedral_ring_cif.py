"""Replay six synthetic C108H198 ring ensembles with unmarked alkene sites.

Each grid cell i goes to physical alkene order[i]. Assembly settings are
independent with the stated occupancies. Draws are iid with one shared map.
The plus and minus models first differ on four draws from the same ring.
Reflections reverse the ring walk and
preserve E/Z. The maps are graph isomorphisms, not rigid motions of poses.

Requires Gemmi and RDKit. Use --write-dir to generate and recheck all files,
or --read-dir to verify existing CIFs and the exact rational TSV tables.
"""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from pathlib import Path

import gemmi
from check_independent_arm_cif import STRIDE, cif, controls, parity, verify_geometry
from check_triene_cif_disorder import chemistry, decoded, identifier
from rdkit import Chem, rdBase

N = 9
SIZE = STRIDE * N
ROW = tuple(range(N))
ORDERS = {
    "p": (0, 1, 2, 3, 4, 6, 8, 5, 7),
    "q": (0, 1, 2, 4, 7, 3, 5, 8, 6),
    "row": ROW,
    "binary": ROW,
}
QUARTER = Fraction(1, 4)
BINARY = ((0, 1), (0, 1), (0, 2))
SIGNS = {"plus": 1, "minus": -1}


def _counts(name):
    """One all-Z setting and the free D9 orbit of E sites {0,1,3}."""
    result = {"Z" * N: 100}
    for j, s in product(ROW, (1, -1)):
        sites = {j, (j + s) % N, (j + 3 * s) % N}
        word = "".join("E" if i in sites else "Z" for i in ROW)
        result[word] = 50 + 10 * (-1, 0, 1)[j % 3] + SIGNS[name] * 5 * s
    assert len(result) == 19 and sum(result.values()) == 1000
    return result


def _place(values, order):
    assert sorted(order) == list(ROW)
    return tuple(values[order.index(i)] for i in ROW)


def _entries(name):
    if name in SIGNS:
        words = _counts(name)
        return [
            entry
            for i in ROW
            for entry in ((None, (0,)), (0, tuple(int(w[i] == "E") for w in words)))
        ]
    if name == "binary":
        return [
            (j, tuple(parity(x & mask) for x in BINARY[j]))
            for i in ROW[:3]
            for mask in (1, 2, 3)
            for j in (i, (i + 1) % 3)
        ]
    arms = controls(N, "uniform")
    return [
        arm
        for pair in _place([arms[2 * i : 2 * i + 2] for i in ROW], ORDERS[name])
        for arm in pair
    ]


def _generate(name, entries):
    text = cif(N, name, entries)
    if name in SIGNS:
        weights = {
            str(i): f"0.{count:03d}"
            for i, count in enumerate(_counts(name).values(), 1)
        }
        variable = "A1"
    elif name == "binary":
        weights = {"1": "0.25", "2": "0.75"}
        variable = "A3"
    else:
        return text
    block = gemmi.cif.read_string(text).sole_block()
    for row in block.find(
        "_atom_site_", ["disorder_assembly", "disorder_group", "occupancy"]
    ):
        if row[0] == variable:
            row[2] = weights[row[1]]
    return block.as_string()


def _settings(name):
    """Expected arm signs, E/Z words and exact independent setting masses."""
    if name in SIGNS:
        for word, count in _counts(name).items():
            bits = tuple(bit for letter in word for bit in (0, int(letter == "E")))
            yield bits, (word, Fraction(count, 1000))
        return
    for setting in product(*(BINARY if name == "binary" else (range(4), range(4)))):
        if name == "binary":
            a, b, c = setting
            sides = ((a, b), (b, c), (c, a))
            mass = QUARTER * (QUARTER if c == 0 else 1 - QUARTER)
        else:
            x, y = setting
            sides = ((x, 0), (0, y), (x, y))
            mass = QUARTER**2
        cells = [(u & mask, v & mask) for u, v in sides for mask in (1, 2, 3)]
        placed = _place(cells, ORDERS[name])
        bits = tuple(parity(z) for pair in placed for z in pair)
        word = "".join("ZE"[parity(a ^ b)] for a, b in placed)
        yield bits, (word, mass)


def _occupancies(block, entries):
    """Identify each local group by its whole shoulder vector, ignoring its name."""
    groups = {}
    weights = {}
    tags = [
        "chemical_conn_number",
        "fract_z",
        "disorder_assembly",
        "disorder_group",
        "occupancy",
    ]
    for number, z, assembly, group, occ in block.find("_atom_site_", tags):
        if assembly == ".":
            assert group == "." and Fraction(occ) == 1
            continue
        key = identifier(assembly), identifier(group)
        weight = Fraction(occ)
        assert weight > 0 and weights.setdefault(key, weight) == weight
        signs = groups.setdefault(key, {})
        j = int(number) - 1
        if j % STRIDE in (4, 7):
            assert j // 6 not in signs
            signs[j // 6] = int(float(z) < 0.5)
    by_assembly = {}
    for (assembly, group), signs in groups.items():
        assert signs, "extra assembly without a shoulder"
        indices = tuple(sorted(signs))
        by_assembly.setdefault(assembly, []).append(
            (indices, tuple(signs[i] for i in indices), weights[assembly, group])
        )
    result = {}
    for rows in by_assembly.values():
        indices = rows[0][0]
        assert all(i == indices for i, _, _ in rows)
        assert indices not in result and sum(w for _, _, w in rows) == 1
        result[indices] = {bits: w for _, bits, w in rows}
        assert len(result[indices]) == len(rows)
    expected = {
        tuple(i for i, (k, _) in enumerate(entries) if k == key)
        for key, _ in entries
        if key is not None
    }
    assert set(result) == expected
    return result


def _geometry(block, entries):
    # The shared geometry checker expects equal weights. On a separate copy
    # only, reset group occupancies after checking the originals.
    copy = gemmi.cif.read_string(block.as_string()).sole_block()
    for row in copy.find(
        "_atom_site_", ["chemical_conn_number", "disorder_assembly", "occupancy"]
    ):
        if row[1] != ".":
            states = entries[(int(row[0]) - 1) // 6][1]
            row[2] = str(1 / len(states))
    counts, _ = verify_geometry(copy, N, entries)
    return counts


def _maps(graph):
    """All full substructure matches, with no atom labels or stereo constraints."""
    matches = graph.GetSubstructMatches(graph, uniquify=False, maxMatches=19)
    assert graph.GetNumAtoms() == graph.GetNumBonds() == SIZE
    assert len(matches) == 18
    maps = {}
    for shift, sign in product(ROW, (1, -1)):
        offset = STRIDE * shift + (STRIDE - 1 if sign < 0 else 0)
        atoms = tuple((offset + sign * j) % SIZE for j in range(SIZE))
        assert atoms in matches
        sites = tuple((shift + sign * i) % N for i in ROW)
        for i, j in enumerate(sites):
            assert {atoms[12 * i + 5], atoms[12 * i + 6]} == {12 * j + 5, 12 * j + 6}
        maps[atoms] = sites
    assert len(set(maps.values())) == 18
    return maps


def _stereo(graph, points):
    mol = Chem.Mol(graph)
    conf = Chem.Conformer(SIZE)
    conf.Set3D(True)
    for i, xyz in enumerate(points):
        conf.SetAtomPosition(i, xyz)
    mol.AddConformer(conf)
    Chem.AssignStereochemistryFrom3D(mol)
    return mol


def _read(block, name, entries):
    weights = _occupancies(block, entries)
    counts = _geometry(block, entries)
    expected = dict(_settings(name))
    graph = chemistry(block, stride=STRIDE)
    law, poses = {}, []
    for points, word in decoded(block, stride=STRIDE, angle_tolerance=1e-4):
        bits = tuple(int(points[12 * i + j][2] < 18 * N) for i in ROW for j in (4, 7))
        mass = prod(
            table[tuple(bits[i] for i in indices)] for indices, table in weights.items()
        )
        assert expected.pop(bits) == (word, mass), "incorrect word or occupancy"
        assert word not in law
        law[word] = mass
        poses.append((word, _stereo(graph, points)))
    assert not expected and counts == Counter(law.keys())
    size = 19 if name in SIGNS else 8 if name == "binary" else 16
    assert len(poses) == size and sum(law.values()) == 1
    return _maps(graph), law, poses


def _check_stereo(poses, maps):
    """Compare every predicted atom map with stereo-aware RDKit matching."""
    for (word, query), (other, target) in product(poses, repeat=2):
        matches = target.GetSubstructMatches(
            query, useChirality=True, uniquify=False, maxMatches=19
        )
        expected = {
            atoms
            for atoms, sites in maps.items()
            if all(word[i] == other[sites[i]] for i in ROW)
        }
        assert set(matches) == expected, (word, other)


def _profile(law, maps, draws):
    """Sum probabilities on simultaneous orbits of ordered word tuples."""
    result = Counter()
    images = {
        word: ["".join(_place(word, sites)) for sites in maps.values()] for word in law
    }
    for words in product(law, repeat=draws):
        orbit = min(zip(*(images[w] for w in words), strict=True))
        result[orbit] += prod(law[w] for w in words)
    assert sum(result.values()) == 1
    return result


def _table(path, rows, write):
    text = "".join("\t".join(map(str, row)) + "\n" for row in rows)
    if write:
        path.write_text(text, encoding="ascii")
    assert path.read_text(encoding="ascii") == text, path


def _compare(folder, laws, maps, write):
    for draws, file in ((1, "single.tsv"), (2, "paired.tsv")):
        profiles = {k: _profile(law, maps, draws) for k, law in laws.items()}
        assert profiles["plus"] == profiles["minus"]
        if draws == 1:
            assert profiles["p"] == profiles["q"] and len(profiles["p"]) == 12
            assert profiles["row"] == profiles["binary"] and len(profiles["row"]) == 5
        else:
            for a, b in (("p", "q"), ("row", "binary")):
                witness = min(profiles[a].keys() - profiles[b].keys())
                print(
                    a,
                    b,
                    "paired orbit",
                    *witness,
                    profiles[a][witness],
                    profiles[b][witness],
                )
        rows = [(*(f"word_{i + 1}" for i in range(draws)), *laws)]
        for key in sorted(set().union(*profiles.values())):
            rows.append((*key, *(v[key] for v in profiles.values())))
        _table(folder / file, rows, write)


def _fourth_order(folder, laws, maps, write):
    """Enumerate exact ordered tuple laws directly, independently of the CLI."""
    for name in SIGNS:
        counts = {word: mass * 1000 for word, mass in laws[name].items()}
        assert counts == _counts(name)
        _table(folder / f"{name}.txt", sorted(counts.items()), write)
    rows = [("draws", "orbits", "different_masses", "witness", "plus", "minus")]
    for order in range(1, 5):
        left, right = (_profile(laws[name], maps, order) for name in SIGNS)
        assert left.keys() == right.keys()
        differing = [key for key in left if left[key] != right[key]]
        assert bool(differing) == (order == 4)
        witness = min(differing) if differing else ()
        rows.append(
            (
                order,
                len(left),
                len(differing),
                ",".join(witness),
                left[witness] if witness else "",
                right[witness] if witness else "",
            )
        )
    _table(folder / "orders.tsv", rows, write)
    print("First difference at order four:", *rows[-1][3:])


def main() -> None:
    """Generate or replay the six files and all derived probability tables."""
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-dir", type=Path)
    mode.add_argument("--read-dir", type=Path)
    args = parser.parse_args()
    write = args.write_dir is not None
    folder = args.write_dir or args.read_dir
    if write:
        folder.mkdir(parents=True, exist_ok=True)
    laws, poses, maps = {}, [], None
    for name in (*ORDERS, *SIGNS):
        path = folder / f"{name}.cif"
        entries = _entries(name)
        if write:
            path.write_text(_generate(name, entries), encoding="ascii")
        block = gemmi.cif.read_file(str(path)).sole_block()
        found, laws[name], molecules = _read(block, name, entries)
        assert maps is None or maps == found
        maps = found
        poses.extend(molecules)
    _check_stereo(poses, maps)
    _table(
        folder / "indexed.tsv",
        [
            ("model", "word", "mass"),
            *((name, w, law[w]) for name, law in laws.items() for w in sorted(law)),
        ],
        write,
    )
    _table(
        folder / "maps.tsv",
        [
            ("sites_zero_based", "atoms_zero_based"),
            *((",".join(map(str, s)), ",".join(map(str, a))) for a, s in maps.items()),
        ],
        write,
    )
    _compare(folder, laws, maps, write)
    _fourth_order(folder, laws, maps, write)
    print(
        f"{len(poses)} poses, {len(poses) ** 2} ordered stereo comparisons, 18 carbon maps."
    )
    print(f"Gemmi {gemmi.__version__}, RDKit {rdBase.rdkitVersion}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    main()
