"""Test deterministic propagation across fully specified alkene ports.

The n-junction ring has 2*n*2**n constitutional maps and 2*n maps
preserving the reference state. The orbit calculation at order three
uses only equality patterns of three equidistant switch positions.
"""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import pairwise, product
from pathlib import Path
from random import Random

from rdkit import Chem as c
from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_graph_law import compare
from stereo_port_law import compare_by_ports

WEIGHTS = ([1, 4, 4], [2, 2, 5])


def twins(n):
    m = c.RWMol()
    for _ in range(10 * n):
        m.AddAtom(c.Atom(6))
    conf = c.Conformer(10 * n)
    conf.Set3D(False)
    for i in range(0, 10 * n, 10):
        m.AddBond(i, i + 1, c.BondType.DOUBLE)
        for j in (2, 6):
            p = [i + 1, i + j, i + j + 1, i + j + 2, i + j + 3, (i + 10) % (10 * n)]
            for k, (a, b) in enumerate(pairwise(p)):
                m.AddBond(a, b, c.BondType.DOUBLE if k == 2 else c.BondType.SINGLE)
        for k, (x, y) in enumerate(
            [
                (0, 0),
                (2, 0),
                (3, -1),
                (5, -2),
                (6, -2),
                (8, -1),
                (3, 1),
                (5, 2),
                (6, 2),
                (8, 3),
            ]
        ):
            conf.SetAtomPosition(i + k, (float(i + x), float(y), 0.0))
    c.SanitizeMol(m)
    for i in range(0, 10 * n, 10):
        b = m.GetBondBetweenAtoms(i, i + 1)
        b.SetStereoAtoms((i - 5) % (10 * n), i + 2)
        b.SetStereo(c.BondStereo.STEREOCIS)
        for j in (2, 6):
            b = m.GetBondBetweenAtoms(i + j + 1, i + j + 2)
            b.SetStereoAtoms(i + j, i + j + 3)
            b.SetStereo(c.BondStereo.STEREOCIS if j == 2 else c.BondStereo.STEREOTRANS)
    m.AddConformer(conf)
    return m.GetMol()


def states(n):
    assert n >= 3 and n % 3 == 0
    x = twins(n)
    for i in (0, 10 * n // 3, 20 * n // 3):
        p = list(range(10 * n))
        p[i + 2 : i + 10] = p[i + 6 : i + 10] + p[i + 2 : i + 6]
        yield c.RenumberAtoms(x, p)


def _expected(n):
    # The all-equal triple orbit has 2n automorphisms. Each orbit with
    # just two equal entries has two, and the all-distinct orbit has one.
    # Signed mass differences in units of 1/729 are -12, 12, 12, 12, -24.
    return Fraction((2 * n + 6) * 12**2 + 24**2, 729**2)


def _oracle(left, right, a=None, b=None):
    reference = compare(left, right, a, b)
    result = compare_by_ports(left, right, a, b)
    assert result["first_difference"] == reference["first_difference"]
    if reference["map"] is None:
        assert result["map"] is None
        assert Fraction(result["weighted_squared_distance"]) == reference[
            "map_count"
        ] * Fraction(reference["squared_tensor_distance"])
    else:
        # Every row with mass on the left must have a target and its
        # normalized multiplicity must be transported by this very map.
        a, b = a or [1] * len(left), b or [1] * len(right)
        identity = tuple(range(left[0].GetNumAtoms()))

        def mass(src, rows, counts, mapping):
            return Fraction(
                sum(
                    weight
                    for dst, weight in zip(rows, counts, strict=True)
                    if mapping
                    in dst.GetSubstructMatches(
                        src, useChirality=True, uniquify=False, maxMatches=100_001
                    )
                ),
                sum(counts),
            )

        for src in left:
            assert mass(src, left, a, identity) == mass(src, right, b, result["map"])
    return result


def _small():
    rng = Random(883)
    chain = [
        c.MolFromSmiles("C/C=C" + "/\\"[a] + "C=C" + "/\\"[a ^ b] + "C")
        for a, b in product(range(2), repeat=2)
    ]
    for _ in range(40):
        order = list(range(6))
        rng.shuffle(order)
        target = [c.RenumberAtoms(m, order) for m in chain]
        a = [rng.randint(1, 6) for _ in chain]
        _oracle(chain, target, a, a[:1] + a[1:3][::-1] + a[3:])
        _oracle(chain, target, a, [1, 2, 3, 4])
    for s in ("C/C=C(\\CC)C", "C1/C=C/CCCCCC1", "CC", "C1CCCC1"):
        m = c.MolFromSmiles(s)
        _oracle([m], [c.RenumberAtoms(m, list(reversed(range(m.GetNumAtoms()))))])
    x, y = map(c.MolFromSmiles, ("C/C=C/C", "C/C=C\\C"))
    assert not _oracle([x], [y])["matching_maps"]
    _oracle([x, x, y], [x, y], [1, 2, 2], [6, 4])
    assert compare_by_ports([x], [c.MolFromSmiles("CCCC")])["first_difference"] == 1
    for s in ("CC(C)C", "C", "CC=CC"):
        m = c.MolFromSmiles(s)
        try:
            compare_by_ports([m], [m])
        except ValueError:
            continue
        raise AssertionError(s)
    print("86 direct comparisons, disjoint constitutions and three rejected inputs.")


def _cycles(mol, n):
    """The long cycles form one affine coset of the short-cycle span."""

    def path(vertices):
        return sum(
            1 << mol.GetBondBetweenAtoms(a, b).GetIdx() for a, b in pairwise(vertices)
        )

    short = []
    base = 0
    for i in range(0, 10 * n, 10):
        a, b = (
            path([i + 1, *range(i + j, i + j + 4), (i + 10) % (10 * n)]) for j in (2, 6)
        )
        short.append(a ^ b)
        base ^= path([i, i + 1]) ^ a
    assert base.bit_count() == 6 * n
    assert all(s.bit_count() == 10 and (s & base).bit_count() == 5 for s in short)
    assert sum(short) == sum(
        1 << b.GetIdx()
        for b in mol.GetBonds()
        if not (b.GetBeginAtomIdx() % 10 < 2 and b.GetEndAtomIdx() % 10 < 2)
    )
    if n <= 6:
        # Generate the orbit by toggling one pair of paths at a time.
        orbit = {base}
        for s in short:
            orbit |= {m ^ s for m in orbit}
        assert len(orbit) == 2**n
        assert all(m.bit_count() == 6 * n for m in orbit)
    pivots = {}
    counts = Counter()
    for ring in mol.GetRingInfo().BondRings():
        mask = sum(1 << b for b in ring)
        counts[len(ring)] += 1
        if len(ring) == 10:
            assert mask in short
        else:
            diff = mask ^ base
            for s in short:
                if s & diff:
                    diff ^= s
            assert len(ring) == 6 * n and not diff
        while mask:
            k = mask.bit_length()
            if k not in pivots:
                pivots[k] = mask
                break
            mask ^= pivots[k]
    assert len(pivots) == n + 1
    assert counts[10] == n and 0 < counts[6 * n] <= 2**n
    print("Reader ring rank", len(pivots), "perimeters", counts[6 * n], "of", 2**n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write-dir", type=Path)
    mode.add_argument("--read-dir", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    print("RDKit", rdBase.rdkitVersion)
    _small()
    for n in (3, 6, 60):
        order = 2 * n * 2**n
        if n < 60:
            rows = list(states(n))
            _cycles(rows[0], n)
            target = [c.RenumberAtoms(m, list(reversed(range(n * 10)))) for m in rows]
            ref = compare(rows, target, *WEIGHTS)
            assert ref["map_count"] == order
            _oracle(rows, target, WEIGHTS[0], WEIGHTS[0])
            result = _oracle(rows, target, *WEIGHTS)
        else:
            folder = args.write_dir or args.read_dir
            x, y = (folder / f"{key}.sdf" for key in ("left", "right"))
            rows = list(states(n))
            if args.write_dir:
                folder.mkdir(parents=True, exist_ok=True)
                for path, counts in zip((x, y), WEIGHTS, strict=True):
                    with c.SDWriter(str(path)) as writer:
                        for mol, count in zip(rows, counts, strict=True):
                            for _ in range(count):
                                writer.write(mol)
            for path, counts in zip((x, y), WEIGHTS, strict=True):
                expected = [
                    m
                    for m, count in zip(rows, counts, strict=True)
                    for _ in range(count)
                ]
                observed = list(c.SDMolSupplier(str(path), removeHs=False))
                for u, v in zip(expected, observed, strict=True):
                    assert c.MolToMolBlock(u) == c.MolToMolBlock(v)
            with c.ForwardSDMolSupplier(str(x), removeHs=False) as reader:
                _cycles(next(reader), n)
            result = compare_by_ports(x, y)
        assert result["first_difference"] == 3
        assert Fraction(result["weighted_squared_distance"]) == _expected(n)
        assert result["matching_maps"] == 18 * n - 30
        print(
            n,
            "junctions,",
            order,
            "constitutional maps,",
            result["matching_maps"],
            "with positive cross-overlap, order 3, weighted squared distance",
            _expected(n),
        )


if __name__ == "__main__":
    main()
