"""Compare twin stereochemical twig words at forks on an exocyclic alkene."""

import argparse
from contextlib import nullcontext
from io import StringIO
from itertools import product
from pathlib import Path

from check_two_ring_alkene_hands import CCW, CW, DOUBLE, SINGLE, ST, read, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def molecule(
    left,
    right,
    spacer=0,
    fork_tags=(CW, CW),
    cis=True,
    matched_refs=False,
    redundant=False,
):
    mol = Chem.RWMol()

    def append(parent, z=6):
        node = mol.AddAtom(Chem.Atom(z))
        mol.AddBond(parent, node, SINGLE)
        return node

    exterior = mol.AddAtom(Chem.Atom(6))
    cl = append(exterior, 17)
    append(exterior, 9)
    root = mol.AddAtom(Chem.Atom(6))
    mol.AddBond(exterior, root, DOUBLE)
    ring = [root]
    for _ in range(9):
        ring.append(append(ring[-1]))
    mol.AddBond(ring[-1], root, SINGLE)
    forks = []
    for ref, words, hand in zip(
        (ring[1], ring[-1]), (left, right), fork_tags, strict=True
    ):
        mol.GetAtomWithIdx(ref).SetChiralTag(
            CCW if matched_refs and ref == ring[-1] else CW
        )
        fork = append(ref)
        forks.append(fork)
        if redundant or words[0] != words[1]:
            mol.GetAtomWithIdx(fork).SetChiralTag(hand)
        for word in words:
            parent = fork
            for _ in range(spacer):
                parent = append(parent)
            for bit in word:
                donor = append(parent)
                append(donor, 9)
                parent = append(donor)
                mol.GetAtomWithIdx(donor).SetChiralTag(CW if bit else CCW)
            append(parent, 17)
    axis = mol.GetBondBetweenAtoms(exterior, root)
    axis.SetStereoAtoms(cl, ring[1])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), (exterior, root), forks


def kind(pair):
    mismatch = sum(a != b for a, b in zip(*pair, strict=True))
    if mismatch == 0:
        return 0
    if mismatch == len(pair[0]):
        return 1
    return 2


def check_case(left, right, *, spacer, fork_tags, cis, mirror, case, stream, public):
    kinds = (kind(left), kind(right))
    assert kinds[0] != kinds[1]
    mol, ends, forks = molecule(left, right, spacer, fork_tags, cis)
    if mirror:
        for atom in mol.GetAtoms():
            if atom.GetChiralTag() in (CW, CCW):
                atom.InvertChirality()
    axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
    expected = "Z" if (kinds[0] > kinds[1]) == cis else "E"
    if public:
        result = read(mol, bond_index=axis)
        end = result.ends[1]
        assert (result.descriptor, end.rule, end.sphere) == (expected, "4a", 2), (
            case,
            result,
        )
    labelled = Chem.Mol(mol)
    rdCIPLabeler.AssignCIPLabels(labelled)
    assert labelled.GetBondWithIdx(axis).GetProp("_CIPCode") == expected, case
    for node, classification in zip(forks, kinds, strict=True):
        atom = labelled.GetAtomWithIdx(node)
        label = atom.GetProp("_CIPCode") if atom.HasProp("_CIPCode") else None
        assert label in ((None,), ("r", "s"), ("R", "S"))[classification], (
            case,
            node,
            label,
        )
    stock_row(stream, case, mol, ends, expected)
    return expected


def check(stream, public):
    full = late = parity = 0
    for size in (1, 2, 3):
        pairs = tuple(product(product((0, 1), repeat=size), repeat=2))
        for left, right in product(pairs, repeat=2):
            if kind(left) != kind(right):
                check_case(
                    left,
                    right,
                    spacer=0,
                    fork_tags=(CW, CW),
                    cis=True,
                    mirror=False,
                    case=f"all-{size}-{full}",
                    stream=stream,
                    public=public,
                )
                full += 1
    for size, spacer in ((4, 0), (8, 4), (16, 12)):
        base = tuple(i % 2 for i in range(size))
        opposite = tuple(1 - i for i in base)
        # Make only the last donor agree or disagree with a full mirror/match.
        options = (
            (base, base),
            (base, opposite),
            (base, (*base[:-1], 1 - base[-1])),
            (base, (*opposite[:-1], base[-1])),
        )
        for left, right, cis, mirror, fork_hand in product(
            options, options, (True, False), (False, True), (CW, CCW)
        ):
            if kind(left) != kind(right):
                check_case(
                    left,
                    right,
                    spacer=spacer,
                    fork_tags=(fork_hand, CW),
                    cis=cis,
                    mirror=mirror,
                    case=f"late-{size}-{late}",
                    stream=stream,
                    public=public,
                )
                late += 1
    for bits, cis, mirror in product(
        product((0, 1), repeat=4), (True, False), (True, False)
    ):
        u, v = bits[:2], bits[2:]
        left, right = (u, v), (u, (v[0], 1 - v[1]))
        letter = check_case(
            left,
            right,
            spacer=1,
            fork_tags=(CCW, CW),
            cis=cis,
            mirror=mirror,
            case=f"parity-{parity}",
            stream=stream,
            public=public,
        )
        assert letter == ("Z" if bool(sum(bits) % 2) == cis else "E"), (bits, letter)
        parity += 1
    return full, late, parity


def compare_words(stream, public):
    count = 0
    for size, spacer in ((1, 0), (2, 0), (3, 0), (4, 0), (8, 3), (16, 8), (32, 12)):
        if size <= 4:
            inputs = product(product((0, 1), repeat=size), repeat=2)
        else:
            word = tuple(int(i % 3 == 1) for i in range(size))
            other = tuple(1 - b for b in word)
            inputs = (
                (word, word),
                (word, other),
                (word, (*word[:-1], 1 - word[-1])),
                (word, (*other[:-1], word[-1])),
            )
        for u, v in inputs:
            complement = tuple(1 - b for b in u)
            expected = "E" if u == v else None if v == complement else "Z"
            for redundant in (False, True) if u == v else (False,):
                mol, ends, _ = molecule(
                    (u, v),
                    (u, complement),
                    spacer=spacer,
                    matched_refs=True,
                    redundant=redundant,
                )
                axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
                case = f"three-{size}-{count}"
                labelled = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(labelled)
                bond = labelled.GetBondWithIdx(axis)
                code = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else None
                assert code == expected, (case, u, v, code)
                if public:
                    result = read(mol, bond_index=axis)
                    assert result.descriptor == expected, (case, u, v, result)
                    if expected is not None:
                        assert (result.ends[1].rule, result.ends[1].sphere) == (
                            "4a",
                            2,
                        ), (case, result)
                    else:
                        assert (result.ends[1].rule, result.ends[1].senior) == (
                            "tie",
                            None,
                        ), (case, result)
                stock_row(stream, case, mol, ends, expected)
                count += 1
    return count


def pseudo_priority(stream, public):
    count = 0
    for size, spacer in ((1, 0), (2, 0), (3, 2), (8, 4)):
        words = (
            product((0, 1), repeat=size) if size <= 3 else ((0, 0, 1, 0, 1, 1, 0, 1),)
        )
        for word in words:
            complement = tuple(1 - b for b in word)
            base_left = None
            for swap, invert, mirror, cis in product((False, True), repeat=4):
                pair = (complement, word) if swap else (word, complement)
                tags = (CCW, CW) if invert else (CW, CCW)
                mol, ends, forks = molecule(
                    pair, pair, spacer, tags, cis, matched_refs=True
                )
                if mirror:
                    for atom in mol.GetAtoms():
                        if atom.GetChiralTag() in (CW, CCW):
                            atom.InvertChirality()
                labelled = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(labelled)
                labels = tuple(
                    labelled.GetAtomWithIdx(i).GetProp("_CIPCode") for i in forks
                )
                assert set(labels) == {"r", "s"}
                left = labels[0] == "r"
                if base_left is None:
                    base_left = left
                assert left == (base_left ^ swap ^ invert), (
                    word,
                    labels,
                    swap,
                    invert,
                    mirror,
                )
                expected = "Z" if left == cis else "E"
                axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
                case = f"pseudo-{size}-{count}"
                assert labelled.GetBondWithIdx(axis).GetProp("_CIPCode") == expected, (
                    case,
                    labels,
                )
                if public:
                    result = read(mol, bond_index=axis)
                    assert (
                        result.descriptor,
                        result.ends[1].rule,
                        result.ends[1].sphere,
                    ) == (expected, "4c", 2), (case, labels, result)
                if stream is not None:
                    row = StringIO()
                    stock_row(row, case, mol, ends, expected)
                    record = row.getvalue()
                    stream.write(record)
                    fields = record.rstrip("\n").split("\t")
                    for fork, label in zip(forks, labels, strict=True):
                        print(
                            f"{case}-atom{fork}",
                            *fields[1:5],
                            fork,
                            label,
                            sep="\t",
                            file=stream,
                        )
                count += 1
    return count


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
        counts = check(stream, not args.oracle_only)
        triples = compare_words(stream, not args.oracle_only)
        pseudo = pseudo_priority(stream, not args.oracle_only)
    print(
        f"Matched {sum(counts)} twin-fork readings ({counts} exhaustive, delayed, parity) plus {triples} three-response comparisons and {pseudo} pseudo-priority comparisons (two fork labels per frame)."
    )
