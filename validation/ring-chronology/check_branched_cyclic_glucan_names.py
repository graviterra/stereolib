"""Read O6-glucosyl-substituted cyclic glucan names with OPSIN and compare entire stereographs."""

import argparse
import csv
import sys
from pathlib import Path

from check_cyclic_glucan_names import EXPORT, ROOT, Case, read_names
from check_glucopyranose_tree_cip import network_molecule
from rdkit import Chem, rdBase

sys.path.insert(0, str(ROOT / "tools"))
from branched_cyclic_glucan_name import branched_cyclic_glucan_name

SAVED = (
    ROOT
    / "docs/papers/data/glycan-mirror-registration/molecular-readbacks.tsv"
)


def make_case(label, tracks, molecule):
    name = branched_cyclic_glucan_name(*tracks)
    for shift in range(1, len(tracks[0])):
        rotated = [track[shift:] + track[:shift] for track in tracks]
        assert branched_cyclic_glucan_name(*rotated) == name, (label, tracks, shift)
    return Case(label, "/".join(tracks), name, molecule)


def saved_cases(path):
    cases = []
    with path.open(encoding="utf-8", newline="") as stream:
        for row in csv.DictReader(stream, delimiter="\t"):
            parts = row["case"].split("-")
            if len(parts) != 3 or parts[0] != "cycle" or parts[2] == "bare":
                continue
            _, anchors, leaves = parts
            assert len(anchors) == len(leaves) == 4
            assert anchors.count("D") == leaves.count("D") == 2
            assert row["residue_hands"] == anchors + leaves
            mol = Chem.MolFromSmiles(row["isomeric_smiles"])
            assert mol is not None
            cases.append(
                make_case("balanced-eight", (anchors, leaves, "aaaa", "aaaa"), mol)
            )
    assert len({case.configuration for case in cases}) == len(cases) == 36
    return cases


def independent_case(tracks):
    anchors, leaves, core_anomers, leaf_anomers = tracks
    n = len(anchors)
    edges = [(i, (i + 1) % n, 4) for i in range(n)]
    edges.extend((n + i, i, 6) for i in range(n))
    flips = []
    for i, (hand, anomer) in enumerate(
        zip(anchors + leaves, core_anomers + leaf_anomers, strict=True)
    ):
        inverted = set(range(1, 6)) if hand == "L" else set()
        if anomer == "b":
            inverted.symmetric_difference_update({1})
        flips.extend((i, c) for c in inverted)
    mol, _ = network_molecule(2 * n, edges, flips, ())
    return make_case("anomer-and-length-controls", tracks, mol)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path, required=True)
    parser.add_argument("--saved", type=Path, default=SAVED)
    parser.add_argument(
        "--export", type=Path, help=f"Write branched-readbacks.tsv, e.g. to {EXPORT}"
    )
    args = parser.parse_args()
    cases = saved_cases(args.saved)
    assert len({case.name for case in cases}) == 10
    cases.extend(
        independent_case(tracks)
        for tracks in (
            ("DD", "LL", "aa", "bb"),
            ("DLD", "DDL", "aab", "aba"),
            ("DDDD", "DDDD", "aaaa", "aaaa"),
            ("DDDD", "DLLD", "aaaa", "abba"),
            ("DLDL", "LLDD", "baba", "abba"),
            ("DLLDD", "DDLLD", "bbaba", "abbab"),
            ("DDDDDD", "DDDDDD", "aaaaaa", "bbbbbb"),
        )
    )
    outputs = read_names(args.opsin_jar, cases)
    rows = []
    for case in cases:
        wire = outputs[case.name]
        parsed = Chem.MolFromSmiles(wire)
        expected = Chem.MolToSmiles(case.molecule)
        assert parsed is not None and Chem.MolToSmiles(parsed) == expected, (
            case.label,
            case.configuration,
        )
        rows.append((case.label, case.configuration, case.name, wire, expected))
    assert len({row[2] for row in rows}) == len({row[4] for row in rows})
    if args.export:
        args.export.mkdir(exist_ok=True, parents=True)
        with (args.export / "branched-readbacks.tsv").open(
            "w", encoding="utf-8", newline=""
        ) as stream:
            table = csv.writer(stream, delimiter="\t", lineterminator="\n")
            table.writerow(
                (
                    "panel",
                    "input",
                    "name",
                    "opsin_smiles",
                    "independent_canonical_smiles",
                )
            )
            table.writerows(rows)
    print(
        f"OPSIN 2.10.0, RDKit {rdBase.rdkitVersion}: {len(rows)} round trips, {len(outputs)} names"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this validation with assertions enabled.")
    main()
