"""Nested pairs of constitutionally identical twigs with terminal CH(F)Cl donors."""

import argparse
from collections import Counter
from contextlib import nullcontext
from io import StringIO
from itertools import product
from pathlib import Path

from check_two_ring_alkene_hands import CCW, CW, DOUBLE, SINGLE, ST, read, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def molecule(left, right, cis=True, *, second_pair=None):
    mol = Chem.RWMol()

    def append(parent, z=6):
        node = mol.AddAtom(Chem.Atom(z))
        mol.AddBond(parent, node, SINGLE)
        return node

    ext = mol.AddAtom(Chem.Atom(6))
    chloride = append(ext, 17)
    append(ext, 9)
    root = mol.AddAtom(Chem.Atom(6))
    mol.AddBond(ext, root, DOUBLE)
    ring = [root]
    for _ in range(9):
        ring.append(append(ring[-1]))
    mol.AddBond(ring[-1], root, SINGLE)
    sites = {}

    def tree(parent, term, path, level):
        v = append(parent)
        sites[path] = v
        if isinstance(term, int):
            append(v, 9)
            append(v, 17)
            hand = term
        else:
            a, b, hand = term
            for i, child in enumerate((a, b)):
                # An alternating methylene spacer separates inward and
                # outward rays constitutionally at every nonterminal fork.
                ray = append(v) if level % 2 == 0 else v
                tree(ray, child, path + str(i), level + 1)
        if hand is not None:
            mol.GetAtomWithIdx(v).SetChiralTag(CW if hand else CCW)

    for ref, term, side in zip(
        (ring[1], ring[-1]), (left, right), ("L", "R"), strict=True
    ):
        mol.GetAtomWithIdx(ref).SetChiralTag(CW if side == "L" else CCW)
        tree(ref, term, side, 0)
        if second_pair is not None:
            other_path = side + "F"
            other_term = second_pair[0] if side == "L" else second_pair[1]
            tree(ref, other_term, other_path, 0)
            append(sites[other_path], 9)
    bond = mol.GetBondBetweenAtoms(ext, root)
    bond.SetStereoAtoms(chloride, ring[1])
    bond.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), (ext, root), sites


def labelled(mol):
    g = Chem.Mol(mol)
    rdCIPLabeler.AssignCIPLabels(g)
    return g


def label(obj):
    return obj.GetProp("_CIPCode") if obj.HasProp("_CIPCode") else None


def term(word):
    if len(word) == 1:
        return word[0]
    mid = len(word) // 2
    left, right = word[:mid], word[mid:]
    return term(left), term(right), None if left == right else 0


def fork_kind(word):
    mid = len(word) // 2
    a, b = word[:mid], word[mid:]
    return 0 if a == b else 1 if b == tuple(1 - bit for bit in reversed(a)) else 2


def check_case(left, right, cis, stream, public, name):
    mol, ends, sites = molecule(term(left), term(right), cis)
    axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
    g = labelled(mol)
    kinds = tuple(map(fork_kind, (left, right)))
    if left == right:
        expected, rule = None, "tie"
    else:
        assert kinds[0] != kinds[1]
        expected, rule = ("Z" if (kinds[0] > kinds[1]) == cis else "E"), "4a"
    assert label(g.GetBondWithIdx(axis)) == expected, (name, left, right)
    stock_atoms = []
    for path, node in sites.items():
        word = left if path[0] == "L" else right
        for digit in path[1:]:
            offset = int(digit) * (len(word) // 2)
            word = word[offset : offset + len(word) // 2]
        letter = label(g.GetAtomWithIdx(node))
        if len(word) == 1:
            assert letter in ("R", "S"), (name, path, letter)
        else:
            assert letter in ((None,), ("s", "r"), ("R", "S"))[fork_kind(word)], (
                name,
                path,
                word,
                letter,
            )
            # Check every marked root against stock. For the sixteen height-two
            # words, also export the internal fork focuses independently.
            if letter and (len(path) == 1 or len(left) == 4):
                stock_atoms.append((node, letter))
    if public:
        result = read(mol, bond_index=axis)
        end = result.ends[1]
        assert (result.descriptor, end.rule, end.sphere) == (
            expected,
            rule,
            2 if rule == "4a" else None,
        ), (name, left, right, result)
    if stream is not None:
        out = StringIO()
        stock_row(out, name, mol, ends, expected)
        record = out.getvalue()
        stream.write(record)
        fields = record.rstrip("\n").split("\t")
        for node, letter in stock_atoms:
            print(
                f"{name}-atom{node}", *fields[1:5], node, letter, sep="\t", file=stream
            )
    return len(stock_atoms)


def check(stream, public):
    panels = Counter()
    atoms = 0
    for h in (1, 2, 3):
        for i, w in enumerate(product((0, 1), repeat=2**h)):
            atoms += check_case(w, w, True, stream, public, f"tie-h{h}-{i}")
            panels["identical arms"] += 1
    # Test all ordered strict unequal-root-class comparisons of height two;
    # this includes ordinary roots with two distinct self-mirror children.
    words = tuple(product((0, 1), repeat=4))
    for i, (a, b) in enumerate(product(words, repeat=2)):
        if fork_kind(a) != fork_kind(b):
            atoms += check_case(a, b, True, stream, public, f"ordered-{i}")
            panels["height-two strict"] += 1
    for h in (2, 3, 4, 5):
        n = 2 ** (h - 1)
        zero = (0,) * n
        one = (1,) * n
        mixed = zero[: n // 2] + one[: n // 2]
        exemplars = (zero + zero, zero + one, zero + mixed)
        for i, (a, b) in enumerate(product(exemplars, repeat=2)):
            if a != b:
                for cis in (False, True):
                    atoms += check_case(
                        a, b, cis, stream, public, f"deep-{h}-{i}-{int(cis)}"
                    )
                    panels["homogeneous extensions"] += 1
    return dict(panels), atoms


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--oracle-only", action="store_true")
    args = parser.parse_args()
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        counts, atoms = check(stream, not args.oracle_only)
    print(
        f"Matched {sum(counts.values())} nested-fork bonds {counts} with {atoms} independent fork-focus rows."
    )
