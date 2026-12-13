"""Compare finite permutation actions with maps recovered from alkene SDFs.

Use the matching directory of six cubane library records with --cage.
Include zeros in population vectors to keep unobserved states in the library.
"""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement
from math import factorial, prod
from pathlib import Path
from random import Random

import check_cubane_action as cube
from check_action_labels import quaternion_generators
from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from regular_stereo_labels import prepare
from stereo_action_ring import export, layout
from stereo_graph_law import compare, indexed_action


def examples():
    # name, permutations, left, right, rank, order of group, width, first difference
    yield "cyclic", [(1, 2, 0)], [0, 1, 2], [0, 2, 1], 1, 3, 1, 3
    yield (
        "multiple",
        [(1, 0, 3, 2, 5, 4)],
        [1, 0, 1, 0, 1, 0],
        [1, 0, 0, 1, 1, 0],
        1,
        2,
        2,
        2,
    )
    yield (
        "quaternion",
        quaternion_generators(),
        [1, 0] * 4,
        [0, 1] + [1, 0] * 3,
        9,
        8,
        1,
        4,
    )
    yield (
        "cage-image",
        [(1, 2, 3, 0, 5, 4), (1, 0, 2, 3, 5, 4)],
        cube.LEFT,
        cube.RIGHT,
        25,
        24,
        1,
        7,
    )
    yield (
        "alternating",
        [(1, 2, 0, 3, 4), (0, 1, 3, 4, 2)],
        [0, 1, 2, 3, 4],
        [0, 2, 1, 3, 4],
        61,
        60,
        1,
        10,
    )
    for p in (3, 5):
        a = tuple(range(1, p)) + (0,)
        shift = tuple(range(p))
        gens = (a + tuple(i + p for i in shift), shift + tuple(i + p for i in a))
        # Both orbits move, independently.
        yield (
            f"product-{p}",
            gens,
            [1] + [0] * (p - 1) + [1] + [0] * (p - 1),
            [0, 1] + [0] * (p - 2) + [0, 1] + [0] * (p - 2),
            1 + p * p,
            p * p,
            1,
            None,
        )
    yield (
        "rank-three",
        [tuple(i ^ a for i in range(8)) for a in (1, 2, 4)],
        [1, 1] + [0] * 6,
        [1, 0, 1] + [0] * 5,
        17,
        8,
        1,
        2,
    )
    yield "fixed", [], [1, 0, 1, 0, 0], [1, 0, 0, 1, 0], 1, 1, 3, 1


def law(group, left, right, order):
    """Direct tensor comparison with multiplicities of ordered strings."""
    total = sum(left)
    assert total == sum(right)
    for k in range(1, order + 1):
        l1 = l2 = 0
        for word in combinations_with_replacement(range(len(left)), k):
            delta = sum(
                prod(left[g[i]] for i in word) - prod(right[g[i]] for i in word)
                for g in group
            )
            if delta:
                multiplicity = factorial(k) // prod(
                    factorial(v) for v in Counter(word).values()
                )
                l1 += multiplicity * abs(delta)
                l2 += multiplicity * delta**2
        if k < order:
            assert l1 == 0
    assert l1
    den = len(group) * total**order
    tv = Fraction(l1, 2 * den)
    if order == total:
        assert tv == Fraction(factorial(total), total**total)
    return tv, Fraction(l2, den**2)


def _blocks(path):
    rows = path.read_bytes().split(b"$$$$\n")
    assert not rows.pop()
    return rows


def _matches(library, path, counts):
    # In this release, expanded files repeat literal library records. Check
    # the indexed frequencies before any comparison modulo automorphisms.
    return Counter(_blocks(path)) == Counter(
        {row: n for row, n in zip(library, counts, strict=True) if n}
    )


def _drawing(mol):
    points = [
        (round(x * 10000), round(y * 10000))
        for x, y, _ in mol.GetConformer().GetPositions()
    ]
    assert len(set(points)) == len(points)
    for bond in mol.GetBonds():
        a, b = points[bond.GetBeginAtomIdx()], points[bond.GetEndAtomIdx()]
        dx, dy = b[0] - a[0], b[1] - a[1]
        for x, y in points:
            if (x - a[0]) * dy == (y - a[1]) * dx:
                assert (x - a[0]) * (x - b[0]) + (y - a[1]) * (y - b[1]) >= 0


def check(folder, case, write, cage):
    name, gens, left, right, rank, size, width, order = case
    spec = {
        "degree": len(left),
        "generators": list(gens),
        "left": list(left),
        "right": list(right),
    }
    directory = folder / name
    if write:
        export(spec, directory, expand=True)
    inp = json.loads((directory / "action.json").read_text())
    assert json.loads(json.dumps(spec)) == inp
    report = json.loads((directory / "result.json").read_text())
    action = prepare(len(left), gens)
    assert len(action.group) == size and action.width == width
    assert report["group_order"] == size and report["bits_per_block"] == width
    assert report["generators_used"] == list(map(list, action.generators))
    assert report["labels"] == list(action.labels)
    source = directory / "library.sdf"
    observed = indexed_action(source, max_maps=size)
    assert set(observed.values()) == set(action.group)
    if name == "cage-image":
        files = {
            key: cube._read(cage / f"{key}.sdf", sum(c))
            for key, c in cube.FILES.items()
        }
        proper, p, q, _ = cube._replay(files, cube.IDENTITY)
        assert set(observed.values()) == proper and left == p and right == q

    # An independent graph test checks every indexed map, including local
    # C=C geometry, by matching each pair of distinct library rows.
    records = list(Chem.SDMolSupplier(str(source), removeHs=False))
    ref = records[0]
    formula = rdMolDescriptors.CalcMolFormula(ref)
    n = ref.GetNumAtoms()
    assert len(records) == len(left) and n == report["atoms"]
    assert report["bonds"] == ref.GetNumBonds()
    readings = layout(action).readings
    for m, word in zip(records, action.words, strict=True):
        _drawing(m)
        for _, u, v, _, block, bit in readings:
            expected = (
                Chem.BondStereo.STEREOE
                if word[block] >> bit & 1
                else Chem.BondStereo.STEREOZ
            )
            assert m.GetBondBetweenAtoms(u, v).GetStereo() == expected
    assert ref.GetNumBonds() - n + 1 == rank == report["cycle_rank"]
    assert len(Chem.GetMolFrags(ref)) == 1
    assert all(b.IsInRing() for b in ref.GetBonds())
    assert all(
        a.GetAtomicNum() == 6
        and a.GetDegree() in (2, 3)
        and not a.GetIsotope()
        and not a.GetAtomMapNum()
        and not a.GetChiralTag()
        and (a.GetDegree() == 2 or a.GetHybridization() == Chem.HybridizationType.SP2)
        for a in ref.GetAtoms()
    )
    assert report["variable_bonds"] == size * width
    for g, permutation in observed.items():
        assert g == tuple(range(n)) or all(i != j for i, j in enumerate(g))
        assert sorted(permutation) == list(range(len(left)))
    varying = 0
    for b in ref.GetBonds():
        if b.GetBondType() == Chem.BondType.DOUBLE:
            sites = {m.GetBondWithIdx(b.GetIdx()).GetStereo() for m in records}
            assert sites <= {Chem.BondStereo.STEREOE, Chem.BondStereo.STEREOZ}
            varying += len(sites) == 2
    assert varying == size * width
    for i, src in enumerate(records):
        for j, dst in enumerate(records):
            actual = dst.GetSubstructMatches(
                src, useChirality=True, uniquify=False, maxMatches=size + 1
            )
            assert set(actual) == {g for g, h in observed.items() if h[i] == j}, (
                name,
                i,
                j,
            )
    positions = list(range(n))
    Random(671).shuffle(positions)
    shuffled = [Chem.RenumberAtoms(m, positions) for m in records]
    assert set(indexed_action(shuffled).values()) == set(action.group)
    x = directory / "left.sdf"
    y = directory / "right.sdf"
    library = _blocks(source)
    assert len(set(library)) == len(left)
    assert _matches(library, x, left) and _matches(library, y, right)
    if tuple(left) != tuple(right):
        assert not _matches(library, y, left) and not _matches(library, x, right)
    measured = compare(x, y)
    assert json.loads(json.dumps(measured)) == report["comparison"]
    assert measured["first_difference"] == order and measured["map_count"] == size
    rows = [
        Chem.RenumberAtoms(m, positions)
        for m in Chem.SDMolSupplier(str(y), removeHs=False)
    ]
    again = compare(x, rows)
    assert again["first_difference"] == order
    if order is not None:
        tv, squared = law(action.group, left, right, order)
        assert (
            Fraction(measured["squared_tensor_distance"])
            == Fraction(again["squared_tensor_distance"])
            == squared
        )
    else:
        assert any(tuple(right[i] for i in g) == tuple(left) for g in action.group)
        tv = squared = 0
    print(
        name,
        formula,
        "maps",
        size,
        "rank",
        rank,
        "varying bonds",
        varying,
        "first",
        order,
        "TV",
        tv,
        "squared",
        squared,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-dir", type=Path)
    mode.add_argument("--read-dir", type=Path)
    parser.add_argument("--cage", type=Path, required=True)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion)
    for case in examples():
        check(
            args.write_dir or args.read_dir, case, args.write_dir is not None, args.cage
        )
    print("All ordered state-pair transporters and independent renumberings agree.")


if __name__ == "__main__":
    main()
