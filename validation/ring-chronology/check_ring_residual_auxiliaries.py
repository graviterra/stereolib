"""Measure the rooted carrier and fork descriptors at every Rule 4a tie in the orbit panel."""

import argparse
import csv
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem

from check_hanson_duplicate_history import check
from check_ring_priority_orbits import TAILS
from check_three_child_class_census import CHILDREN, ROWS, drawing
from centres_rule4a_inheritance import classpaths, run_java


def measure(args):
    with TemporaryDirectory() as tmp, args.table.open("w", newline="") as table:
        work = Path(tmp)
        stock, inherited = classpaths(work, args.centres, args.sort_source)
        run_java(work, "-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp",
                 stock, "-d", work, Path(__file__).with_name("UnmarkedForkRows.java"))
        writer = csv.writer(table, delimiter="\t", lineterminator="\n")
        writer.writerow(("shape", "policy", "model", "endpoint", "left_carrier", "left_fork",
                         "right_carrier", "right_fork", "left_children", "right_children"))
        for shape, size in zip(TAILS, (108, 45, 45, 13), strict=True):
            source = args.orbits / shape
            children = [(tag, t) for (tag, _), t in zip(CHILDREN, TAILS[shape], strict=True)]
            marked = drawing(ROWS[0], ROWS[0], children=children)
            sites = {a.GetAtomMapNum(): a.GetIdx() for a in Chem.MolFromSmiles(marked).GetAtoms()
                     if a.GetAtomMapNum()}
            paths = [",".join(str(sites[i+s]) for i in (41, 31, 21, 61, 11)) for s in (0, 1)]
            with (source / "comparisons.tsv").open() as f:
                ties = {r["model"]: r for r in csv.DictReader(f, delimiter="\t")
                        if r["stock_rule"] != "4a"}
            check(len(ties), size)
            panel = work / "tie.smi"
            panel.write_text("".join(l for l in (source / "representatives.smi").read_text().splitlines(True)
                                     if l.split()[1] in ties))
            for policy, cp in (("stock", stock), ("inherited", inherited)):
                trace = run_java(work, "-cp", os.pathsep.join((str(work), cp)),
                                 "com.simolecule.centres.UnmarkedForkRows", panel, sites[51],
                                 *paths, "--with-parents")
                for (name, r), line in zip(ties.items(), trace.splitlines(), strict=True):
                    title, letter, left, _, _, right, _, _, lc, lf, rc, rf = line.split("\t")
                    check((title, letter), (name, r[f"{policy}_descriptor"]))
                    check((lc, rc), ("R", "S"))
                    check((lf, rf), tuple("Unknown" if r[k] == "-" else r[k] for k in
                                         ("left_fork_aux", "right_fork_aux")))
                    writer.writerow((shape, policy, name, letter, lc, lf, rc, rf, left, right))
    print("Observed the predicted live carrier and fork auxiliaries in all 211 late decisions under both policies.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("orbits", "centres", "sort-source", "table"):
        parser.add_argument("--" + option, required=True, type=Path)
    measure(parser.parse_args())
