"""Test whether a Rule 4a class-1 value is ever consulted in the binary 0/2 panel."""

import argparse
import csv
import os
import sys
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_hanson_duplicate_history import check

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from centres_rule4a_inheritance import checked_bytes, classpaths, labels, run_java, structure_input

SOURCE_SHA = "4456f600d9adbf1ef61b41cbb54d59c09db99fa4145e10e0231de4dfabeb4f61"
PANEL_SHA = "5d3804fe79160b3949ff62f685119fcfb12b129f8994995b5b8b642e92b743d4"
COORDINATE_SHA = "8b65da4309fe035c509063de4ca9a824a0c5dc50269d5ba086ceccf912c608d2"
TRIPPED = "Rule4a ordinal reached class 1: "
GUARD = f'throw new AssertionError("{TRIPPED}" + lab);'.encode()


def measure(args):
    panel = checked_bytes(args.panel, PANEL_SHA).decode()
    coordinates = checked_bytes(args.coordinates, COORDINATE_SHA)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        ordinary = work / "ordinary.sdf"
        ordinary.write_bytes(coordinates)
        stock, candidate = classpaths(work, args.centres, args.sort_source)
        source = checked_bytes(args.rule_source, SOURCE_SHA)
        check(source.count(b"return 1;"), 1)
        guarded_source = work / "Rule4a.java"
        guarded_source.write_bytes(source.replace(b"return 1;", GUARD))
        classes = work / "guard-classes"
        classes.mkdir()
        run_java(work, "-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp",
                 args.centres.resolve(), "-d", classes, guarded_source)

        words = ["".join(w) for w in product("02", repeat=3)]
        titles = {f"{left}_{right}" for left, right in product(words, repeat=2)}
        controls = {}
        for line in panel.splitlines(keepends=True):
            _, title = line.split()
            if title in titles or title == "011_100":
                controls[title] = line
        check(set(controls), titles | {"011_100"})
        zero_two = work / "binary.smi"
        zero_two.write_text("".join(controls[k] for k in sorted(titles)))
        positive = work / "positive.smi"
        positive.write_text(controls["011_100"])

        results = []
        for policy, baseline_cp in (("stock", stock), ("candidate", candidate)):
            guarded_cp = os.pathsep.join((str(classes), baseline_cp))
            binary_vectors = {}
            for path, expected in ((zero_two, 64), (ordinary, 2)):
                records, names = structure_input(path, work)
                before = labels(work, baseline_cp, records, names)
                guarded = labels(work, guarded_cp, records, names)
                check(guarded, before)
                check(len(guarded), expected)
                if path == zero_two:
                    binary_vectors = dict(guarded)
                else:
                    check(dict(guarded), {
                        f"ring9-L{left}-R{right}-flip0": binary_vectors[f"{left}_{right}"]
                        for left, right in (("022", "200"), ("200", "022"))
                    })
                for title, vector in guarded:
                    results.append((policy, path.suffix, title, "assigned", vector))
            records, names = structure_input(positive, work)
            [(title, _)] = labels(work, baseline_cp, records, names)
            try:
                labels(work, guarded_cp, records, names)
            except ValueError as error:
                if f"java.lang.AssertionError: {TRIPPED}" not in str(error):
                    raise
                results.append((policy, ".smi", title, "class-1 guard fired", ""))
            else:
                raise ValueError(f"The {policy} guard missed the pseudoasymmetric control")
    with args.table.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("policy", "format", "record", "outcome", "descriptors"))
        writer.writerows(results)
    print("Both guarded policies preserve 64 SMILES and two coordinate assignments each. "
          "Both stop at a class-1 visit on the positive control.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ("panel", "coordinates", "centres", "sort-source", "rule-source", "table"):
        cli.add_argument("--" + option, type=Path, required=True)
    measure(cli.parse_args())
