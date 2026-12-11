"""Realize all 729 pairs of three Rule 4a classes on one hydrocarbon with a bicyclic alkene core.

The SMILES encode relative to a fixed atom order. Erase the construction tags
before any assignment. The stock tracer also reads the auxiliary descriptors
on the actual alkene-rooted digraph, in the earlier constitutional order.
"""

import argparse
import csv
import os
import re
import subprocess
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula

from check_hanson_duplicate_history import check, java
from check_late_isotope_transfer import check_stock_comparisons, compare_carriers, encode, labels
from centres_rule4a_inheritance import classpaths
from check_unmarked_fork_census import check_retained, class_rank, staged

TOOL = Path(__file__).resolve().parents[2] / "tools" / "centres_rule4a_inheritance.py"
ROWS = tuple(product(range(3), repeat=3))
CHILDREN = ((21, "C1CC1"), (61, "CCC"), (11, "CC"))
SECOND_DONOR = (("@", "@"), ("@@", "@@"), ("@", "@@"))


def fork(side, row, children=None, hand="@"):
    def donor(hand, distal, tail):
        return f"[C{hand}H](C)[C{distal}H](C){tail}"

    branches = []
    for (tag, tail), rank in zip(CHILDREN if children is None else children, row, strict=True):
        first = donor("@", "@", tail)
        second = donor(*SECOND_DONOR[rank], tail)
        branches.append(f"[C@H:{tag + side}]({first}){second}")
    senior, middle, junior = branches
    return f"[C{hand}:{31 + side}]({junior})({middle}){senior}"


def drawing(left, right, *, children=None, fork_hands=("@", "@")):
    return (
        f"C7/[CH:50]=[C:51]8\\[C@H:41]({fork(0, left, children, fork_hands[0])})CCCC"
        f"[C@H:43]7CCCC[C@@H:42]8{fork(1, right, children, fork_hands[1])}"
    )


def name(left, right):
    return "_".join("".join(map(str, row)) for row in (left, right))


def constitution():
    marked = drawing(ROWS[0], ROWS[0])
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in Chem.MolFromSmiles(marked).GetAtoms()
             if a.GetAtomMapNum()}
    mol = Chem.MolFromSmiles(re.sub(r":\d+(?=\])", "", marked))
    check(CalcMolFormula(mol), "C102H192")
    check({(a.GetAtomicNum(), a.GetIsotope(), a.GetAtomMapNum()) for a in mol.GetAtoms()},
          {(6, 0, 0)})
    bond = mol.GetBondBetweenAtoms(sites[50], sites[51])
    check(min(len(r) for r in mol.GetRingInfo().BondRings() if bond.GetIdx() in r), 9)
    hydrogens = Chem.AddHs(mol)
    for side in (0, 1):
        parent = sites[31 + side]
        order = [sites[tag + side] for tag, _ in CHILDREN]
        for i, sphere in enumerate((5, 6)):
            result = compare_carriers(hydrogens, parent, order[i:i + 2])
            check((result.rule, result.sign, result.first.sphere), ("1a", 1, sphere))
    return sites


def run(centres, sort_source, out):
    if not __debug__:
        raise ValueError("The comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    sites = constitution()
    out.mkdir(parents=True, exist_ok=True)
    smiles = out / "all.smi"
    cases = tuple(product(ROWS, repeat=2))
    rdkit = {}
    child_sites = [sites[tag + side] for side in (0, 1) for tag, _ in CHILDREN]
    with smiles.open("w") as structures, (out / "rd.tsv").open("w") as records:
        for left, right in cases:
            key = name(left, right)
            smi = re.sub(r":\d+(?=\])", "", drawing(left, right))
            mol = Chem.MolFromSmiles(smi)
            vector = labels(mol)
            check(tuple(class_rank(vector.get(i, "-")) for i in child_sites), left + right)
            rdkit[key] = encode(vector)
            records.write(f"{key}\t{rdkit[key]}\n")
            structures.write(f"{smi}\t{key}\n")

    with (out / "centres.tsv").open("w") as table:
        subprocess.run([sys.executable, TOOL, "--centres", centres, "--sort-source",
                        sort_source, smiles], check=True, stdout=table)
    paths = [",".join(str(sites[tag + side]) for tag in (41, 31, 21, 61, 11))
             for side in (0, 1)]
    with TemporaryDirectory() as directory:
        java("-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", centres,
             "-d", directory, Path(__file__).with_name("UnmarkedForkRows.java"))
        trace = java("-cp", os.pathsep.join((directory, str(centres.resolve()))),
                     "com.simolecule.centres.UnmarkedForkRows", smiles.resolve(),
                     sites[51], *paths)
    (out / "live.tsv").write_text(trace)
    changes = 0
    prefixes = {"stock": [], "candidate": []}
    with (out / "centres.tsv").open() as observed, (out / "census.tsv").open("w") as table:
        writer = csv.writer(table, delimiter="\t", lineterminator="\n")
        writer.writerow(("left", "right", "stock", "inherited", "changed"))
        for (left, right), row, trace_line in zip(
            cases, csv.DictReader(observed, delimiter="\t"), trace.splitlines(), strict=True
        ):
            key = name(left, right)
            check(row["title"], key)
            check(row["stock"], rdkit[key])
            title, letter, *orders = trace_line.split("\t")
            check((title, len(orders)), (key, 6))
            for side, ranks in enumerate((left, right)):
                check_retained(ranks, tuple(child_sites[3 * side:3 * side + 3]),
                               orders[3 * side:3 * side + 3])
            # The equal-row cases exercise later rules. Their E is an observed control.
            stock = "Z" if staged(left) > staged(right) else "E"
            inherited = "Z" if left > right else "E"
            check(letter, stock)
            stock_vector = row["stock"].split()
            check(stock_vector[:2], [f"{sites[i] + 1}{stock}" for i in (50, 51)])
            check(row["inherited"].split(), [f"{sites[i] + 1}{inherited}" for i in (50, 51)]
                  + stock_vector[2:])
            if 1 not in left + right:
                check(any(v.endswith(("s", "r")) for v in stock_vector), False)
            for policy, descriptor in (("stock", stock), ("candidate", inherited)):
                sign = 1 if descriptor == "Z" else -1
                prefix = [0] * (5 if left == right else 4) + [sign]
                prefixes[policy].append([((sites[51], sites[41], sites[42]), descriptor, prefix)])
            changes += stock != inherited
            writer.writerow((*key.split("_"), stock, inherited, int(stock != inherited)))
    with TemporaryDirectory() as directory:
        stock_cp, candidate_cp = classpaths(Path(directory), centres, sort_source)
        for policy, cp in (("stock", stock_cp), ("candidate", candidate_cp)):
            check_stock_comparisons(smiles, cp, prefixes[policy], out / f"{policy}-prefixes.tsv")
    check(changes, 108)
    print(f"{len(cases)} ordered records, {changes} E/Z changes, {changes // 2} unordered reversals")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--centres", type=Path, required=True)
    parser.add_argument("--sort-source", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    run(args.centres, args.sort_source, args.out)
