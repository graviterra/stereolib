"""Exact and mirror-orbit equality of rooted ligands read from a ring alkene."""

import argparse
from collections import Counter
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_nested_twin_forks import CCW, CW, SINGLE, label, labelled, molecule, term
from check_two_ring_alkene_hands import read, stock_row
from rdkit import Chem


def mirror(word):
    return tuple(1 - bit for bit in reversed(word))


def reporter(a, b, orbit):
    reference = term(mirror(a)) if orbit else term(a)
    mol, ends, sites = molecule((term(a), term(b), 0), (term(a), reference, 0))
    return add_markers(mol, ends, (sites["L"], sites["R"]), favour_right=True)


def add_markers(mol, ends, forks, *, favour_right):
    graph = Chem.RWMol(mol)
    (ring,) = graph.GetRingInfo().AtomRings()
    start = ring.index(ends[1])
    left_carrier = mol.GetBondBetweenAtoms(*ends).GetStereoAtoms()[1]
    step = 1 if ring[(start + 1) % len(ring)] == left_carrier else -1

    def append(parent, atomic_number):
        node = graph.AddAtom(Chem.Atom(atomic_number))
        graph.AddBond(parent, node, SINGLE)
        return node

    markers = []
    for distance in (2, -2):
        right = distance < 0
        parent = ring[(start + distance * step) % len(ring)]
        graph.GetAtomWithIdx(parent).SetChiralTag(CCW if right else CW)
        fork = append(parent, 6)
        graph.GetAtomWithIdx(fork).SetChiralTag(CCW)
        markers.append(fork)
        for second in (False, True):
            leaf = append(fork, 6)
            append(leaf, 9)
            append(leaf, 17)
            graph.GetAtomWithIdx(leaf).SetChiralTag(
                CW if right == favour_right and second else CCW
            )

    Chem.SanitizeMol(graph)
    return graph.GetMol(), ends, forks, markers


def cases():
    for size in (1, 2, 4):
        words = tuple(product((0, 1), repeat=size))
        for a, b in product(words, repeat=2):
            for orbit in (False, True):
                yield "all pairs", a, b, orbit
    for a in product((0, 1), repeat=8):
        yield "self-mirror", a, mirror(a), False
    for size in (8, 16, 32):
        chiral = (1,) + (0,) * (size - 1)
        symmetric = (0, 1) * (size // 2)
        for a in (chiral, symmetric):
            near_copy = (*a[:-1], 1 - a[-1])
            for b in dict.fromkeys((a, mirror(a), near_copy)):
                for orbit in (False, True):
                    yield "deep controls", a, b, orbit


def run(stream):
    counts = Counter()
    for number, (panel, a, b, orbit) in enumerate(cases()):
        mol, ends, forks, markers = reporter(a, b, orbit)
        expected = "E" if b == a or (orbit and b == mirror(a)) else "Z"
        sphere = 3 if b == (mirror(a) if orbit else a) else 2
        axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
        g = labelled(mol)
        assert label(g.GetBondWithIdx(axis)) == expected, (a, b, orbit, expected)
        kinds = []
        for fork in (*forks, *markers):
            letter = label(g.GetAtomWithIdx(fork))
            kinds.append(0 if letter is None else 1 if letter in ("r", "s") else 2)
        assert kinds[2:] == [0, 1] and (kinds[0] == kinds[1]) == (sphere == 3)
        if sphere == 2:
            assert (kinds[0] > kinds[1]) == (expected == "Z")
        reading = read(mol, bond_index=axis)
        assert (reading.descriptor, reading.ends[1].rule, reading.ends[1].sphere) == (
            expected,
            "4a",
            sphere,
        ), (a, b, orbit, reading)
        stock_row(stream, f"nested-tree-{number}", mol, ends, expected)
        counts[panel, expected, sphere] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    args = parser.parse_args()
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        counts = run(stream)
    for key, count in sorted(counts.items()):
        print(*key, count, sep="\t")
    print(f"Matched {counts.total()} ring readings.")
