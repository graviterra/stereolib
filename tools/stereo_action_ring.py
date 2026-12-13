"""Realize a finite permutation action as indexed alkene records on one carbon graph.

Input JSON fields degree, generators, left and right give a positive number of
states, zero-based permutations of those states, and two lists of nonnegative
integer multiplicities in state order. An empty generator list is permitted.
The output library contains the chosen states. Other possible alkene words
on the same skeleton are outside that library. Coordinates are a 2D encoding
of local bond relations, with crossings. No 3D or stability claim is made.
"""

import argparse
import json
from dataclasses import dataclass
from itertools import pairwise
from math import ceil, sqrt
from pathlib import Path
from random import Random

from rdkit import Chem

if __package__:
    from .regular_stereo_labels import prepare
    from .stereo_graph_law import compare, indexed_action
else:
    from regular_stereo_labels import prepare
    from stereo_graph_law import compare, indexed_action


@dataclass(frozen=True)
class Layout:
    atoms: tuple[tuple[float, float], ...]
    bonds: tuple[tuple[int, int, int], ...]
    readings: tuple[tuple[int, int, int, int, int, int], ...]
    stride: int
    group_order: int

    def molecule(self, word):
        """Encode a local bit by the same or opposite sides of the two carbon ports."""
        if len(word) != self.group_order:
            raise ValueError("expected one integer label per block")
        mol = Chem.RWMol()
        points = list(self.atoms)
        for _before, u, _v, after, block, bit in self.readings:
            if word[block] >> bit & 1:
                x, y = points[after]
                points[after] = x, 2 * points[u][1] - y
        if len(set(points)) != len(points):
            raise ArithmeticError("duplicate atom positions")
        for _ in points:
            mol.AddAtom(Chem.Atom(6))
        doubles = []
        for a, b, order in self.bonds:
            mol.AddBond(
                a, b, Chem.BondType.DOUBLE if order == 2 else Chem.BondType.SINGLE
            )
            if order == 2:
                doubles.append((a, b))
        Chem.SanitizeMol(mol)
        conf = Chem.Conformer(len(points))
        conf.Set3D(False)
        for i, (x, y) in enumerate(points):
            conf.SetAtomPosition(i, (float(x), float(y), 0.0))
        mol.AddConformer(conf)
        for u, v in doubles:
            a, b = (
                next(
                    n.GetIdx()
                    for n in mol.GetAtomWithIdx(i).GetNeighbors()
                    if n.GetIdx() != j
                )
                for i, j in ((u, v), (v, u))
            )
            bond = mol.GetBondBetweenAtoms(u, v)
            bond.SetStereoAtoms(a, b)
            same = (points[a][1] - points[u][1]) * (points[b][1] - points[v][1]) > 0
            bond.SetStereo(
                Chem.BondStereo.STEREOCIS if same else Chem.BondStereo.STEREOTRANS
            )
        return mol.GetMol()


def _product(g, h):
    return tuple(g[i] for i in h)


def layout(action):
    """Return a connected skeleton and a common, fixed indexing of its sites."""
    order = len(action.group)
    index = {g: i for i, g in enumerate(action.group)}
    d = len(action.generators)
    width = action.width
    per_line = ceil(sqrt(order))
    atoms, bonds, readings = [], [], []

    def add(x, y):
        atoms.append((ox + x, oy + y))
        return len(atoms) - 1

    def chain(vertices):
        bonds.extend((u, v, 1) for u, v in pairwise(vertices))

    def site(x, y, bit):
        # A horizontal isolated CH=CH has one dedicated spacer on each end.
        a, u, v, b = add(x - 1, y - 1), add(x, y), add(x + 1, y), add(x + 2, y - 1)
        bonds.extend(((a, u, 1), (u, v, 2), (v, b, 1)))
        if bit < width:
            readings.append((a, u, v, b, i, bit))
        return a, b

    stride = 0
    links = []
    starts = []
    ends = []
    for i, g in enumerate(action.group):
        start = len(atoms)
        ox = (i % per_line) * (12 + 6 * (d + width))
        oy = (i // per_line) * (14 + 4 * d)
        if d < 2:
            # Three distinguishable gaps orient a repeated cyclic block.
            last = None
            for j in range(max(3, width)):
                a, b = site(6 * j, 0, j)
                if last is None:
                    starts.append(a)
                else:
                    chain(
                        [
                            last,
                            *[add(6 * j - 4 + k, 2) for k in range(min(j - 1, 2))],
                            a,
                        ]
                    )
                last = b
            a, b = add(-3, 2), add(-2, 2)
            chain([a, b, starts[-1]])
            starts[-1] = a
            ends.append(last)
        else:
            hubs = [add(6 * (j // 2) + 2 * (j % 2), 0) for j in range(2 * d - 2)]
            for j in range(0, len(hubs), 2):
                bonds.append((hubs[j], hubs[j + 1], 2))
                if j:
                    chain([hubs[j - 1], add(3 * j - 3, 1), add(3 * j - 1, 1), hubs[j]])
            for j, s in enumerate(action.generators):
                out = max(0, j - 1)
                dest = index[_product(g, s)]
                y = 2 if j == 0 else -2 - 4 * (j - 1)
                path = [hubs[out]]
                for k in range(j):
                    path.append(
                        add(2 * k + 1, y + 1)
                        if k
                        else add(6 * (out // 2) + 2 * (out % 2) - 0.6, -1)
                    )
                # Generator j has j+1 leading and j+2 trailing methylenes.
                # Extra data sites on the first link have two spacers between.
                for k in range(max(1, width) if j == 0 else 1):
                    a, b = site(2 * j - 5 * k, y, k if j == 0 else width)
                    chain([*path, a])
                    path = [b]
                for k in range(j):
                    path.append(add(2 * j + 3 + 2 * k, y + 1))
                # Place the last spacer relative to the target junction.
                destx = (dest % per_line) * (12 + 6 * (d + width))
                desty = (dest // per_line) * (14 + 4 * d)
                inside = len(hubs) - 1 - out
                terminal = add(
                    destx - ox + 6 * (inside // 2) + 2 * (inside % 2) + 0.6,
                    desty - oy + (1 if j == 0 else -1),
                )
                chain([*path, terminal])
                links.append((terminal, dest, inside))
        if i and len(atoms) - start != stride:
            raise ArithmeticError("inconsistent block size")
        stride = len(atoms) - start
    if d < 2:
        for i, g in enumerate(action.group):
            dest = index[_product(g, action.generators[0])] if d else i
            chain([ends[i], starts[dest]])
    else:
        bonds.extend((a, b * stride + c, 1) for a, b, c in links)
    # De-align long connecting bonds without changing the horizontal double
    # bonds or the sides of their ports. Keep four decimals for V2000.
    fixed = {v for a, b, p in bonds if p == 2 for v in (a, b)}
    rng = Random(431)
    points = tuple(
        (
            round(x + rng.randint(-450, 450) / 10000, 4),
            y if j in fixed else round(y + rng.randint(-450, 450) / 10000, 4),
        )
        for j, (x, y) in enumerate(atoms)
    )
    return Layout(points, tuple(bonds), tuple(readings), stride, order)


def _write(path, molecules, counts):
    with Chem.SDWriter(str(path)) as writer:
        for mol, count in zip(molecules, counts, strict=True):
            for _ in range(count):
                writer.write(mol)


def _counts(spec, name):
    values = spec[name]
    if (
        not isinstance(values, list)
        or len(values) != spec["degree"]
        or any(type(v) is not int or v < 0 for v in values)
        or not sum(values)
    ):
        raise ValueError(
            f"{name} must have a nonnegative count per state and positive total"
        )
    return values


def export(spec, folder, *, max_order=256, expand=False):
    """Write the library and verify its population comparison from SDF readback.

    With expand=True also write one record per unit of mass in each population.
    A library is always one record per state, including states of weight zero.
    """
    if not isinstance(spec, dict) or set(spec) != {
        "degree",
        "generators",
        "left",
        "right",
    }:
        raise ValueError("expected degree, generators, left and right")
    n = spec["degree"]
    if type(n) is not int or n < 1 or not isinstance(spec["generators"], list):
        raise ValueError("expected positive integer degree and a generator list")
    left, right = _counts(spec, "left"), _counts(spec, "right")
    action = prepare(n, spec["generators"], max_order=max_order)
    structure = layout(action)
    molecules = [structure.molecule(word) for word in action.words]
    folder = Path(folder)
    folder.mkdir(parents=True, exist_ok=True)
    library = folder / "library.sdf"
    _write(library, molecules, [1] * n)

    # Read back all states, including those absent from the two populations.
    records = list(Chem.SDMolSupplier(str(library), removeHs=False))
    if len(records) != n or any(m is None for m in records):
        raise ValueError("incomplete SDF readback")
    observed = indexed_action(library, max_maps=max_order)
    blocks = {g: i for i, g in enumerate(action.group)}
    if len(observed) != len(blocks):
        raise ArithmeticError("readback changed the group order")
    for h in action.group:
        atom_map = tuple(
            blocks[_product(h, g)] * structure.stride + j
            for g in action.group
            for j in range(structure.stride)
        )
        if observed.get(atom_map) != h:
            raise ArithmeticError(
                "atom map failed to realize the specified state permutation"
            )

    def select(counts):
        return [m for m, c in zip(records, counts, strict=True) if c], [
            c for c in counts if c
        ]

    x, a = select(left)
    y, b = select(right)
    result = compare(x, y, a, b, max_maps=max_order)
    if expand:
        _write(folder / "left.sdf", molecules, left)
        _write(folder / "right.sdf", molecules, right)
        again = compare(folder / "left.sdf", folder / "right.sdf", max_maps=max_order)
        if again != result:
            raise ArithmeticError("explicit population readback disagrees")
    report = {
        "group_order": len(action.group),
        "generators_used": action.generators,
        "bits_per_block": action.width,
        "labels": action.labels,
        "variable_bonds": len(structure.readings),
        "atoms": len(structure.atoms),
        "bonds": len(structure.bonds),
        "cycle_rank": len(structure.bonds) - len(structure.atoms) + 1,
        "comparison": result,
    }
    for name, data in (("action", spec), ("result", report)):
        (folder / f"{name}.json").write_text(
            json.dumps(data, indent=2) + "\n", encoding="ascii"
        )
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("folder", type=Path)
    parser.add_argument("--max-order", type=int, default=256)
    parser.add_argument(
        "--expand",
        action="store_true",
        help="write left.sdf and right.sdf with repeated rows",
    )
    args = parser.parse_args()
    try:
        data = json.loads(args.instance.read_text(encoding="utf-8"))
        report = export(data, args.folder, max_order=args.max_order, expand=args.expand)
    except (ValueError, OSError, RuntimeError) as exc:
        parser.error(str(exc))
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
