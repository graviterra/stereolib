"""Compare complete stock and trial descriptor strings with independent reader observations."""
import argparse
import csv
from collections import Counter, defaultdict
from pathlib import Path

# Each tuple gives the total records, changed records, and prior three-reader
# observation table. The frozen controls test exact agreement with stock.
PANELS = {
    "census-refined.sdf": (81, 6, "census/atoms.tsv"),
    "structures.sdf": (18, 12, "hydro/atoms.tsv"),
    "acyclic.sdf": (6, 4, "acyclic/readings.tsv"),
    "ring-witnesses-relaxed.sdf": (24, 12, "previous/endocyclic-atoms.tsv"),
    "jmol-coordinate-witnesses.sdf": (4, 2, "previous/tetrahedral-atoms.tsv"),
    "compounds.smi": (300, 0, None),
    "compounds_2d.sdf": (300, 0, None),
    "compounds_3d.sdf": (300, 0, None),
    "archive429.sdf": (429, 0, None),
    "donors.sdf": (1024, 0, None),
}


def expected_labels(path):
    models = defaultdict(dict)
    with path.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            name = row.get("model") or row["record"]
            index = int(row["atom_zero_based"]) + 1
            if index in models[name]:
                raise ValueError(f"Duplicate reading for {name} at {index}")
            models[name][index] = row["centres"], row["jmol"]
    return {
        name: tuple(" ".join(f"{i}{sites[i][col]}" for i in sorted(sites) if sites[i][col] != "-")
                    for col in range(2))
        for name, sites in models.items()
    }


def verify(observations, folder):
    expected = {name: expected_labels(folder / path) for name, (_, _, path) in PANELS.items() if path}
    seen = defaultdict(set)
    totals, changed = Counter(), Counter()
    with observations.open() as f:
        for row in csv.DictReader(f, delimiter="\t"):
            name, title = row["structure"], row["title"]
            if name not in PANELS or int(row["record_index"]) != totals[name] or title in seen[name]:
                raise ValueError(f"Unexpected record or order in {name}: {title}")
            observed = row["stock"], row["inherited"]
            if name in expected:
                if observed != expected[name].get(title):
                    raise ValueError(f"Independent full-label comparison failed for {name}, {title}")
            elif observed[0] != observed[1]:
                raise ValueError(f"The trial changed a historical/control record in {name}: {title}")
            totals[name] += 1
            changed[name] += observed[0] != observed[1]
            seen[name].add(title)
    for name, (count, difference, _) in PANELS.items():
        if (totals[name], changed[name]) != (count, difference):
            raise ValueError(f"Incomplete or unexpected result for {name}")
        if name in expected and seen[name] != set(expected[name]):
            raise ValueError(f"Incomplete three-reader observations for {name}")
    print("All 133 paired vectors reproduce the stock and Jmol observations, including 36 changes.")
    print("All 900 published encodings, 429 historical records and 1,024 donor controls preserve stock output.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, required=True)
    parser.add_argument("--observations", type=Path, required=True)
    args = parser.parse_args()
    verify(args.table, args.observations)
