"""Replay parent-fork stereochemistry on a C102H184 endocyclic alkene.

Each of the two constitutionally tied branches carries a tetrahedral child and
two donors. A donor word specifies its successive two CH frames. Swapping the
two donors in SMILES inverts the child's local frame for the same structure.
Reflection complements every frame. All map tags are removed before assignment.
"""

import argparse
import csv
import os
import re
import sys
from collections import Counter
from dataclasses import dataclass
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_hanson_duplicate_history import check, java
from check_late_isotope_transfer import (
    check_stock_comparisons,
    compare_carriers,
    encode,
    labels,
)
from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from centres_rule4a_inheritance import classpaths

WORDS = ("00", "01", "10", "11")
ABSENT = ("0", "00", "00")
PSEUDO = ("0", "00", "11")
ORDINARY = ("0", "00", "01")
SAME_CLASS_DIASTEREOMER = ("0", "01", "01")
BRANCH_TAGS = (21, 61, 11)


def complement(bits):
    return bits.translate(str.maketrans("01", "10"))


def exchange(signature):
    hand, first, second = signature
    return complement(hand), second, first


def canonical(signature):
    return min(signature, exchange(signature))


def mirror(signature):
    return tuple(map(complement, signature))


def relation(first, second):
    if canonical(first) == canonical(second):
        return 0
    return 1 if canonical(first) == canonical(mirror(second)) else 2


def branch_class(signature):
    _, first, second = signature
    return 0 if first == second else 1 if first == complement(second) else 2


def rank(descriptor):
    return {None: 0, "null": 0, "Unknown": 0, "s": 1, "r": 1, "S": 2, "R": 2}[descriptor]


def child(tag, tail, signature):
    def hand(bit):
        return "@" if bit == "0" else "@@"

    def donor(word):
        return f"[C{hand(word[0])}H](C)[C{hand(word[1])}H](C){tail}"

    frame, first, second = signature
    return f"[C{hand(frame)}H:{tag}]({donor(first)}){donor(second)}"


@dataclass(frozen=True)
class Record:
    name: str
    left: tuple
    right: tuple
    sign: int | None = None
    rule: str = "4a"
    fork_hand: str = "@"
    flip: bool = False

    def drawing(self):
        def arm(side, branches):
            senior, other, junior = [
                child(tag + side, tail, signature)
                for tag, tail, signature in zip(
                    BRANCH_TAGS, ("C1CC1", "C1CC1", "CC"), branches, strict=True
                )
            ]
            return f"[C{self.fork_hand}:{31 + side}]({junior})({other}){senior}"

        direction = "/" if self.flip else "\\"
        return (
            f"C7/[CH:50]=[C:51]8{direction}[C@H:41]({arm(0, self.left)})CCCC"
            f"[C@H:43]7CCCC[C@@H:42]8{arm(1, self.right)}"
        )


def controls():
    same = (ABSENT, ABSENT, ABSENT)
    mirrored = (ABSENT, mirror(ABSENT), ABSENT)
    different = (ABSENT, SAME_CLASS_DIASTEREOMER, ABSENT)
    active_singleton = (ABSENT, ABSENT, ORDINARY)
    ordinary_mirror = (ORDINARY, mirror(ORDINARY), ABSENT)
    ordinary_root_flip = (ORDINARY, ("1", *ORDINARY[1:]), ABSENT)
    ordinary_same = (ORDINARY, ORDINARY, ABSENT)
    pseudo_same = (PSEUDO, PSEUDO, ABSENT)
    return [
        Record("singleton-exposed", active_singleton, same, 1),
        Record("singleton-preempted", active_singleton, different, -1),
        Record("singleton-preempted-invert-forks", active_singleton, different, -1, fork_hand="@@"),
        Record("singleton-preempted-invert-alkene", active_singleton, different, -1, flip=True),
        Record("singleton-unconfigured-forks", active_singleton, different, 1, fork_hand=""),
        Record("all-zero-ordinary-left", different, same, 1),
        Record("all-zero-ordinary-right", same, different, -1),
        Record("all-zero-pseudo-over-absent", same, mirrored, -1),
        Record("all-zero-ordinary-over-pseudo", mirrored, different, -1),
        Record("same-auxiliaries-pseudo-left", ordinary_mirror, ordinary_root_flip, -1),
        Record("same-auxiliaries-pseudo-right", ordinary_root_flip, ordinary_mirror, 1),
        Record(
            "same-auxiliaries-invert-forks", ordinary_mirror, ordinary_root_flip, -1, fork_hand="@@"
        ),
        Record(
            "same-auxiliaries-reverse-alkene", ordinary_mirror, ordinary_root_flip, -1, flip=True
        ),
        Record(
            "ordinary-children-donor-exchange",
            (ORDINARY, exchange(ORDINARY), ABSENT),
            ordinary_same,
            -1,
            "4b",
        ),
        Record("pseudo-child-mirror", (PSEUDO, mirror(PSEUDO), ABSENT), pseudo_same, 1, "4b"),
        Record("pseudo-child-root-flip", (PSEUDO, ("1", *PSEUDO[1:]), ABSENT), pseudo_same, 1),
    ]


def signature_pairs():
    branches = sorted({canonical(s) for s in product("01", WORDS, WORDS)})
    check(Counter(branch_class(s) for s in branches), {0: 4, 1: 4, 2: 8})
    pairs = list(product(branches, repeat=2))
    check(Counter(relation(a, b) for a, b in pairs), {0: 16, 1: 12, 2: 228})
    return [Record("-".join((*a, *b)), (a, b, ABSENT), (a, b, ABSENT)) for a, b in pairs]


def verify_constitution(marked):
    mol = Chem.MolFromSmiles(marked)
    sites = {atom.GetAtomMapNum(): atom.GetIdx() for atom in mol.GetAtoms() if atom.GetAtomMapNum()}
    mol = Chem.MolFromSmiles(re.sub(r":\d+(?=\])", "", marked))
    check(
        {(a.GetAtomicNum(), a.GetIsotope(), a.GetAtomMapNum()) for a in mol.GetAtoms()}, {(6, 0, 0)}
    )
    check(CalcMolFormula(mol), "C102H184")
    bond = mol.GetBondBetweenAtoms(sites[50], sites[51])
    check(min(len(r) for r in mol.GetRingInfo().BondRings() if bond.GetIdx() in r), 9)
    mol = Chem.AddHs(mol)
    for side in (0, 1):
        fork = sites[31 + side]
        a, b, c = (sites[t + side] for t in BRANCH_TAGS)
        for first, second, expected in (
            (a, b, (None, 0, None)),
            (a, c, ("1a", 1, 5)),
            (b, c, ("1a", 1, 5)),
        ):
            order = compare_carriers(mol, fork, (first, second))
            check((order.rule, order.sign, order.first.sphere if order.first else None), expected)
    return sites


def read_panel(records, panel_name, sites, classes, cp_by_policy, out):
    smiles = out / f"{panel_name}.smi"
    vectors = []
    prefixes = []
    with smiles.open("w") as source:
        for rec in records:
            smi = re.sub(r":\d+(?=\])", "", rec.drawing())
            source.write(f"{smi}\t{rec.name}\n")
            vector = labels(Chem.MolFromSmiles(smi))
            for side, arm in enumerate((rec.left, rec.right)):
                parent = relation(*arm[:2]) if rec.fork_hand else 0
                check(rank(vector.get(sites[31 + side])), parent)
                check(
                    tuple(rank(vector.get(sites[t + side])) for t in BRANCH_TAGS),
                    tuple(map(branch_class, arm)),
                )
            vectors.append(vector)
            if rec.sign is not None:
                descriptor = "Z" if (rec.sign == 1) != rec.flip else "E"
                check((vector[sites[50]], vector[sites[51]]), (descriptor, descriptor))
                prefix = [0] * (4 if rec.rule == "4a" else 5) + [rec.sign]
                prefixes.append([((sites[51], sites[41], sites[42]), descriptor, prefix)])
    paths = [",".join(str(sites[t + s]) for t in (41, 31, *BRANCH_TAGS)) for s in (0, 1)]
    for policy, cp in cp_by_policy.items():
        signature_hands = Counter()
        live = java(
            "-cp",
            os.pathsep.join((str(classes), cp)),
            "com.simolecule.centres.UnmarkedForkRows",
            smiles,
            sites[51],
            *paths,
            "--with-parents",
        )
        with (out / f"{panel_name}-{policy}.tsv").open("w", newline="") as table:
            writer = csv.writer(table, delimiter="\t", lineterminator="\n")
            writer.writerow(
                (
                    "name",
                    "alkene",
                    "left_children",
                    "left_shallow",
                    "left_complete",
                    "right_children",
                    "right_shallow",
                    "right_complete",
                    "left_carrier",
                    "left_fork",
                    "right_carrier",
                    "right_fork",
                    "RDKit_one_based_vector",
                )
            )
            for rec, vector, line in zip(records, vectors, live.splitlines(), strict=True):
                fields = line.split("\t")
                check(len(fields), 12)
                check(fields[:2], [rec.name, vector[sites[51]]])
                check((fields[8], fields[10]), ("R", "S"))
                for side, arm in enumerate((rec.left, rec.right)):
                    aux = tuple(fields[2 + 3 * side].split(","))
                    check(tuple(map(rank, aux)), tuple(map(branch_class, arm)))
                    expected = relation(*arm[:2]) if rec.fork_hand else 0
                    check(rank(fields[9 + 2 * side]), expected)
                    if not rec.fork_hand:
                        check(fields[9 + 2 * side], "null")
                    if rec.name.startswith("same-auxiliaries"):
                        check(aux, ("S", "R", "Unknown"))
                if rec.sign is None:
                    check(fields[9], fields[11])
                    signature_hands[fields[9]] += 1
                writer.writerow((*fields, encode(vector)))
        if prefixes:
            check_stock_comparisons(
                smiles, cp, prefixes, out / f"{panel_name}-{policy}-prefixes.tsv"
            )
        else:
            check(signature_hands, {"Unknown": 16, "r": 6, "s": 6, "R": 114, "S": 114})


def run(centres, sort_source, out):
    if not __debug__:
        raise ValueError("The signed comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    out = out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    panel = controls()
    sites = verify_constitution(panel[0].drawing())
    with TemporaryDirectory() as dirname:
        work = Path(dirname)
        stock, inherited = classpaths(work, centres, sort_source)
        classes = work / "trace"
        classes.mkdir()
        java(
            "-m",
            "jdk.compiler/com.sun.tools.javac.Main",
            "-proc:none",
            "-cp",
            stock,
            "-d",
            classes,
            Path(__file__).with_name("UnmarkedForkRows.java"),
        )
        policies = {"stock": stock, "inherited": inherited}
        read_panel(panel, "controls", sites, classes, policies, out)
        read_panel(signature_pairs(), "signatures", sites, classes, policies, out)
    print(
        "Verified 16 signed endocyclic controls and all 256 ordered branch-signature pairs on both ring routes."
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("centres", "sort-source", "out"):
        cli.add_argument("--" + arg, type=Path, required=True)
    args = cli.parse_args()
    run(args.centres, args.sort_source, args.out)
