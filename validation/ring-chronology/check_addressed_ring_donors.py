"""Select a pendant leaf hand through a pair of matching dibrominated tails."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_two_ring_alkene_hands import (
    CCW,
    CW,
    DOUBLE,
    SINGLE,
    ST,
    observed,
    read,
    stock_row,
)
from rdkit import Chem


def molecule(height, delay, address, word, cis=True):
    mol = Chem.RWMol()

    def append(parent, z=6):
        node = mol.AddAtom(Chem.Atom(z))
        mol.AddBond(parent, node, SINGLE)
        return node

    exterior = mol.AddAtom(Chem.Atom(6))
    chloride = append(exterior, 17)
    append(exterior, 9)
    root = mol.AddAtom(Chem.Atom(6))
    mol.AddBond(exterior, root, DOUBLE)
    ring = [root]
    for _ in range(2 * height + 7):
        ring.append(append(ring[-1]))
    mol.AddBond(ring[-1], root, SINGLE)

    def decorate(parent, depth, index, right, tail_class):
        node = append(parent)
        if depth == height:
            append(node, 53)
            chain = node
            for _ in range(delay + 1):
                chain = append(chain)
            if index == address:
                append(chain, 35)
                append(chain, 35)
            for _ in range(tail_class + 2):
                chain = append(chain)
            tag = CW if word[index] else CCW
        else:
            append(node, (9, 17, 35)[depth % 3])
            decorate(node, depth + 1, 2 * index, right, (tail_class + 1) % 3)
            decorate(node, depth + 1, 2 * index + 1, right, (tail_class + 2) % 3)
            tag = CW if right else CCW
        mol.GetAtomWithIdx(node).SetChiralTag(tag)

    for right, reference in enumerate((ring[1], ring[-1])):
        decorate(reference, 0, 0, right, 0)
        # Left neighbours are root, outward ring, pendant; right neighbours
        # are outward ring, root, pendant. Equal tags make opposite hands.
        mol.GetAtomWithIdx(reference).SetChiralTag(CW)
    axis = mol.GetBondBetweenAtoms(exterior, root)
    axis.SetStereoAtoms(chloride, ring[1])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), (exterior, root)


def check_case(height, delay, address, word, cis, reverse, stream, public):
    mol, ends = molecule(height, delay, address, word, cis)
    if reverse:
        ids = list(reversed(range(mol.GetNumAtoms())))
        mol = Chem.RenumberAtoms(mol, ids)
        ends = tuple(ids.index(i) for i in ends)
    axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
    expected = "E" if bool(word[address]) == cis else "Z"
    case = f"h{height}-L{delay}-word{''.join(map(str, word))}-a{address}-cis{int(cis)}-rev{int(reverse)}"
    assert observed(mol, axis) == expected, case
    if public:
        result = read(mol, bond_index=axis)
        assert (result.descriptor, result.ends[1].rule, result.ends[1].sphere) == (
            expected,
            "4b",
            height + 2,
        ), (case, result)
    stock_row(stream, case, mol, ends, expected)


def check(stream, public):
    counts = []
    for height in (1, 2, 3):
        count = 0
        for word in product((0, 1), repeat=2**height):
            for address in range(len(word)):
                check_case(height, 1, address, word, True, False, stream, public)
                count += 1
        counts.append(count)
    controls = 0
    word = (1, 0, 1, 0)
    for address, cis, reverse in product(range(4), (True, False), (True, False)):
        check_case(2, 12, address, word, cis, reverse, stream, public)
        controls += 1
    word = (1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 1)
    for address in range(16):
        check_case(4, 1, address, word, True, address % 2 == 1, stream, public)
    return counts, controls


def canonical_controls():
    prior = Chem.GetUseLegacyStereoPerception()
    Chem.SetUseLegacyStereoPerception(False)
    try:
        for height in (2, 3):
            leaves = 2**height
            graphs = set()
            for address in range(leaves):
                mol, _ = molecule(height, 1, address, [0] * leaves)
                graphs.add(Chem.MolToSmiles(mol, isomericSmiles=False))
            assert len(graphs) == leaves, height

            actual, mirrors, constitutions = set(), set(), set()
            for word in product((0, 1), repeat=leaves):
                mol, _ = molecule(height, 1, 1, word)
                constitutions.add(Chem.MolToSmiles(mol, isomericSmiles=False))
                expected = "E" if word[1] else "Z"
                for mirror, keys in ((False, actual), (True, mirrors)):
                    if mirror:
                        for atom in mol.GetAtoms():
                            if atom.GetChiralTag() in (CW, CCW):
                                atom.InvertChirality()
                    Chem.SetDoubleBondNeighborDirections(mol)
                    smiles = Chem.MolToSmiles(mol)
                    graph = Chem.MolFromSmiles(smiles)
                    (axis,) = (b for b in graph.GetBonds() if b.GetBondType() == DOUBLE)
                    assert observed(graph, axis.GetIdx()) == expected, (
                        height,
                        word,
                        mirror,
                    )
                    keys.add(smiles)
            assert len(constitutions) == 1 and constitutions <= graphs
            assert len(actual) == len(mirrors) == 2**leaves and actual.isdisjoint(
                mirrors
            ), height
            print(
                f"Height {height}: {len(graphs)} address constitutions; {len(actual)} fixed-address stereoisomers and {len(mirrors)} disjoint mirrors round-tripped."
            )
    finally:
        Chem.SetUseLegacyStereoPerception(prior)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--oracle-only", action="store_true")
    args = parser.parse_args()
    canonical_controls()
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        counts, controls = check(stream, not args.oracle_only)
    print(
        f"Matched {sum(counts)} addressed bond records ({counts} by height) plus {controls} delayed controls and 16 four-level probes."
    )
