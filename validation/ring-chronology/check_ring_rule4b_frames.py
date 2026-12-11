"""Perturb the methine or donor frames in each equal-row control, with opposed fork hands."""

import argparse
import csv
import re
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_hanson_duplicate_history import check
from check_late_isotope_transfer import encode, labels
from check_three_child_class_census import CHILDREN, ROWS, drawing
from check_tied_child_ring_census import SHAPES
from centres_rule4a_inheritance import classpaths, labels as java_labels, structure_input

CHILD = re.compile(r"\[C@H:(?:11|12|21|22|61|62)\]")
DONOR = re.compile(r"\[C@@?H\]")
TAILS = {"strict": tuple(t for _, t in CHILDREN), **SHAPES}


def invert(match):
    token = match[0]
    return token.replace("@@", "@") if "@@" in token else token.replace("@", "@@")


def run(args):
    check(rdBase.rdkitVersion, "2025.09.6")
    args.out.mkdir(parents=True, exist_ok=True)
    structures = args.out / "frames.smi"
    observed = {}
    configurations = {}
    with structures.open("w") as out:
        for shape, tails in TAILS.items():
            children = tuple((tag, tail) for (tag, _), tail in zip(CHILDREN, tails, strict=True))
            for row, child_flip, donor_flip in product(ROWS, (0, 1), (0, 1)):
                marked = drawing(row, row, children=children, fork_hands=("@", "@@"))
                check(len(CHILD.findall(marked)), 6)
                check(len(DONOR.findall(marked)), 24)
                if child_flip:
                    marked = CHILD.sub(invert, marked)
                if donor_flip:
                    marked = DONOR.sub(invert, marked)
                smiles = re.sub(r":\d+(?=\])", "", marked)
                word = "".join(map(str, row))
                key = f"{shape}_{word}_{child_flip}{donor_flip}"
                print(smiles, key, sep="\t", file=out)
                vector = labels(Chem.MolFromSmiles(smiles))
                if 2 in row:
                    expected = "Z" if child_flip else "E"
                elif 0 in row:
                    expected = "E" if donor_flip else "Z"
                else:
                    expected = "z"
                check((vector[1], vector[2]), (expected, expected))
                observed[key] = encode(vector)
                configurations[key] = (shape, word, child_flip, donor_flip, expected)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        stock, candidate = classpaths(work, args.centres, args.sort_source)
        records, names = structure_input(structures, work)
        for cp in (stock, candidate):
            check(java_labels(work, cp, records, names), list(observed.items()))
    check(len(configurations), 432)
    with (args.out / "frames.tsv").open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(("shape", "row", "invert_children", "invert_donors", "endpoint", "vector"))
        for key, settings in configurations.items():
            writer.writerow((*settings, observed[key]))
    print("Verified all 432 frame perturbations in RDKit and both Centres policies.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ("centres", "sort-source", "out"):
        cli.add_argument("--" + option, type=Path, required=True)
    run(cli.parse_args())
