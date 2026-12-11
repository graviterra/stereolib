"""Build and verify strict side-specific integer ranks from complete endpoint tables."""

import argparse
import csv
from itertools import combinations, product
from pathlib import Path

from check_hanson_duplicate_history import check

COUNTS = {"strict": 54, "top": 27, "bottom": 27, "all": 11}
LETTERS = {"E": False, "Z": True, "seqCis": True}


def measure(shape, root, output):
    with (root / shape / "comparisons.tsv").open() as stream:
        records = list(csv.DictReader(stream, delimiter="\t"))
    for policy in ("stock", "inherited"):
        table = {tuple(r["model"].split("_")): LETTERS[r[f"{policy}_descriptor"]] for r in records}
        arms = sorted({x for x, _ in table})
        check(len(arms), COUNTS[shape])
        check(len(records), len(arms) ** 2)
        check(set(table), set(product(arms, repeat=2)))
        rows = {x: {y for y in arms if table[x, y]} for x in arms}
        for a, b in combinations(arms, 2):
            if rows[a] - rows[b] and rows[b] - rows[a]:
                raise ValueError(f"Checkerboard: {a}, {b}, {min(rows[a]-rows[b])}, {min(rows[b]-rows[a])}")
        left = {x: 2 * len(rows[x]) + 2 for x in arms}
        right = {y: 1 + max((left[x] for x in arms if y not in rows[x]), default=0)
                 for y in arms}
        for (x, y), win in table.items():
            check(left[x] > right[y], win)
        for x in arms:
            output.writerow((shape, policy, x, left[x], right[x]))
        print(f"{shape} {policy}: {len(set(left.values()))} nested row neighborhoods, "
              f"{len(table)} inequalities checked")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--observations", type=Path, required=True)
    parser.add_argument("--table", type=Path, required=True)
    args = parser.parse_args()
    with args.table.open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(("shape", "policy", "arm", "left_rank", "right_rank"))
        for shape in COUNTS:
            measure(shape, args.observations, writer)
