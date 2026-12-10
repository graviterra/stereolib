"""Compare independently configured rail words on the sulfur-rung alkene ladders."""

import argparse
import csv
from collections import Counter
from io import StringIO
from itertools import product
from pathlib import Path
from random import Random

from check_rule5_ladders import ladder, read, stock_labels, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def prediction(left, right, cis):
    sphere = 1
    for i, (lhand, rhand) in enumerate(zip(left, right, strict=True)):
        like_left = lhand == left[0]
        like_right = rhand == right[0]
        if like_left != like_right:
            return "4b", sphere, int(like_right), "Z" if cis == like_left else "E"
        sphere += 2 if i % 2 == 0 else 1
    if left[0] == right[0]:
        return "tie", None, None, None
    return (
        "5",
        1,
        int(left[0] == "S"),
        "seqCis" if cis == (left[0] == "R") else "seqTrans",
    )


def check_public(mol, root, index, rails, expected, budget):
    rule, sphere, side, descriptor = expected
    result = read(mol, bond_index=index, max_states=budget)
    end = next(e for e in result.ends if e.atom == root)
    assert result.descriptor == descriptor, (expected, result)
    if side is None:
        assert (end.senior, end.rule, end.sphere) == (None, None, None)
        assert end.physical_exchange_atoms > 0 and end.unfolded_occurrences is None
    else:
        assert (end.rule, end.sphere, end.senior) == (rule, sphere, rails[side][0]), (
            expected,
            end,
        )
    return end


def exhaustive(output, classpath, oracle_only):
    counts = Counter()
    frames = StringIO()
    stock = {}
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "rank",
                "left",
                "right",
                "cis",
                "rule",
                "sphere",
                "senior_side",
                "prediction",
                "rdkit",
                "public",
                "smiles",
            )
        )
        for rank in range(1, 5):
            words = ["".join(bits) for bits in product("RS", repeat=rank)]
            stock_groups = set()
            for left, right, cis in product(words, words, (False, True)):
                mol, ends, rails, index = ladder(left, cis, right_word=right)
                expected = prediction(left, right, cis)
                rule, sphere, side, descriptor = expected
                oracle = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(oracle)
                axis = oracle.GetBondWithIdx(index)
                wire = axis.GetProp("_CIPCode") if axis.HasProp("_CIPCode") else None
                assert wire == {"seqCis": "z", "seqTrans": "e"}.get(
                    descriptor, descriptor
                ), (left, right, cis, expected, wire)
                if not oracle_only:
                    check_public(mol, ends[1], index, rails, expected, 100_000)
                writer.writerow(
                    (
                        rank,
                        left,
                        right,
                        cis,
                        rule,
                        sphere,
                        side,
                        descriptor,
                        wire,
                        None if oracle_only else descriptor,
                        Chem.MolToSmiles(mol),
                    )
                )
                counts[rank, rule] += 1
                group = (rule, sphere, side, cis)
                if classpath and group not in stock_groups:
                    stock_groups.add(group)
                    name = f"{left}-{right}-cis{int(cis)}"
                    stock_row(frames, name, mol, ends, wire)
                    stock[name] = wire or "-"
    if classpath:
        output.with_suffix(".stock-input.tsv").write_text(frames.getvalue())
        actual = stock_labels(frames.getvalue(), classpath)
        assert stock == actual, [
            (k, v, actual[k]) for k, v in stock.items() if v != actual[k]
        ]
        output.with_suffix(".stock-observed.tsv").write_text(
            "case\tstock_Centres\n" + "".join(f"{k}\t{v}\n" for k, v in actual.items())
        )
    print("ordered word pairs in both geometries", sorted(counts.items()))


def large(output):
    rank = 256
    left = ("RSSR" * rank)[:rank]
    complement = str.maketrans("RS", "SR")
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "rank",
                "left",
                "right",
                "cis",
                "shuffle_seed",
                "rule",
                "sphere",
                "senior_side",
                "descriptor",
                "retained",
                "unfolded",
            )
        )
        for first in (left, left.translate(complement)):
            for same in (first, first.translate(complement)):
                for right in (same, same[:-1] + same[-1].translate(complement)):
                    for cis, seed in product((False, True), (None, 1717)):
                        mol, ends, rails, _ = ladder(first, cis, right_word=right)
                        order = list(range(mol.GetNumAtoms()))
                        if seed is not None:
                            Random(seed).shuffle(order)
                            mol = Chem.RenumberAtoms(mol, order)
                        partner, root = (order.index(x) for x in ends)
                        rails = [[order.index(rail[0])] for rail in rails]
                        idx = mol.GetBondBetweenAtoms(partner, root).GetIdx()
                        expected = prediction(first, right, cis)
                        end = check_public(mol, root, idx, rails, expected, 6244)
                        assert (
                            end.retained_occurrences == 0
                            and end.unfolded_occurrences is None
                        )
                        writer.writerow(
                            (
                                rank,
                                first,
                                right,
                                cis,
                                seed,
                                *expected,
                                end.retained_occurrences,
                                end.unfolded_occurrences,
                            )
                        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classpath")
    parser.add_argument("--oracle-only", action="store_true")
    parser.add_argument("--large", type=Path)
    args = parser.parse_args()
    exhaustive(args.output, args.classpath, args.oracle_only)
    if args.large:
        large(args.large)
