"""Reproduce the four-view RDKit/Jmol comparison on the saved endocyclic molecules."""

import argparse
import csv
import json
from collections import Counter
from pathlib import Path
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem

from random_ring_rdkit import read
from random_ring_screen import reference

FIXTURES = Path(__file__).parent / "random-rings" / "endocyclic-closure"


def reverse_axis(case):
    return dict(case, name=case["name"] + "-reverse", bonds=[
        [b, a, k] if k == 2 else [a, b, k] for a, b, k in case["bonds"]
    ])


def check_lean(replay, expected, ordinary):
    rows = [line.split() for line in replay.read_text().splitlines()]
    stored = (FIXTURES / "expected.tsv").read_text().splitlines()
    if [" ".join(row) for row in rows] != stored:
        raise ValueError("diagnostic replay differs from expected.tsv")
    baseline = []
    counts = Counter()
    for row, reference_row in zip(rows, expected, strict=True):
        name, kind, original, mirror, swapped, swapped_mirror = row
        if name != reference_row[0] or kind != "bond" or original != mirror or swapped != swapped_mirror:
            raise ValueError(f"{name}: incomplete or mirror-sensitive diagnostic")
        labels = []
        for code in (original, swapped):
            tag, sep, comparisons = code.partition("=")
            fields = (comparisons if sep else code).split("/")
            if len(fields) == 1:
                fields *= 4
            if len(fields) != 4 or not set(fields) <= {"E", "Z"}:
                raise ValueError(f"{name}: malformed diagnostic {code}")
            if sep and (tag != "sym-" + fields[0] or fields[0] != fields[1]
                        or fields[2] != fields[3] or fields[0] == fields[2]):
                raise ValueError(f"{name}: inconsistent exchange prediction {code}")
            labels.append(fields)
        a, b = labels
        if b != [a[0], a[1], a[3], a[2]]:
            raise ValueError(f"{name}: reversing the tuple changed a physical construction")
        if reference_row[1:] != [a[0], a[0], b[0], b[0], a[2], a[2], b[2], b[2]]:
            raise ValueError(f"{name}: independent and shared-root predictions disagree with reader traces")
        category = "exchange" if original.startswith("sym-") else "sensitive" if "/" in original else "invariant"
        counts[category] += 1
        published = original if category == "invariant" else "?"
        baseline.append(f"{name} bond {published} {published}")
    if ordinary.read_text().splitlines() != baseline:
        raise ValueError("ordinary endpoint differs from the unconditional projection")
    print(f"Lean diagnostics reproduced {dict(counts)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-replay", type=Path, required=True)
    parser.add_argument("--ordinary-replay", type=Path, required=True)
    args = parser.parse_args()
    if rdkit.__version__ != "2025.09.6":
        raise ValueError(f"reference requires RDKit 2025.09.6, found {rdkit.__version__}")
    Chem.SetUseLegacyStereoPerception(False)
    cases = [json.loads(line) for line in (FIXTURES / "cases.jsonl").read_text().splitlines()]
    reversed_cases = [reverse_axis(case) for case in cases]
    with (FIXTURES / "readers.tsv").open() as handle:
        expected = list(csv.reader(handle, delimiter="\t"))[1:]
    with TemporaryDirectory() as scratch:
        jmol = reference(cases + reversed_cases, Path(scratch))
    observed = []
    counts = Counter()
    for case, reversed_case in zip(cases, reversed_cases, strict=True):
        pair = (case, reversed_case)
        jmol_views = [jmol[c["name"], "bond", view] for c in pair for view in ("original", "mirror")]
        rdkit_views = [read(c, mirror, False)["bond"] for c in pair for mirror in (False, True)]
        observed.append([case["name"], *jmol_views, *rdkit_views])
        if rdkit_views[0] != rdkit_views[2]:
            counts["rdkit_order_changes"] += 1
        if jmol_views[0] != jmol_views[2]:
            counts["jmol_order_changes"] += 1
    if observed != expected:
        for row, saved in zip(observed, expected):
            if row != saved:
                raise ValueError(f"{row[0]} gave {row[1:]}, expected {saved}")
        raise ValueError(f"reference length {len(observed)}, stored length {len(expected)}")
    check_lean(args.lean_replay, expected, args.ordinary_replay)
    print(f"{len(observed)} records reproduced in four views per reader. "
          f"Bond reversal changed {counts['rdkit_order_changes']} RDKit readings "
          f"and {counts['jmol_order_changes']} Jmol readings.")


if __name__ == "__main__":
    main()
