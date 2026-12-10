"""Replay the acyclic mass reporter on the 226 archived labelled hydrocarbon skeletons.

Use --source to select the original 452-row endpoint table and --tsv to export
one row per replayed endpoint. Counts distinguish carbon-13-only derivatives
from derivatives containing deuterium. All indices are archived physical IDs.
"""

import argparse
import csv
import sys
from collections import Counter
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_isotope_order_reporter import build

SOURCE = ROOT / "docs/papers/data/alkene-endpoint-comparisons/tree.tsv"
FIELDS = (
    "skeleton",
    "mapped_derivative",
    "end",
    "port_0",
    "port_1",
    "mixed_rows",
    "first_mixed_path",
    "reporter_atoms",
    "clockwise",
    "reporter_senior",
    "archived_rule",
    "archived_sphere",
    "archived_senior",
    "agrees",
    "isotope_class",
)


def restore(smiles):
    params = Chem.SmilesParserParams()
    params.removeHs = False
    mol = Chem.MolFromSmiles(smiles, params)
    assert mol is not None
    physical_ids = [a.GetAtomMapNum() - 1 for a in mol.GetAtoms()]
    assert sorted(physical_ids) == list(range(len(physical_ids)))
    mol = Chem.RenumberAtoms(
        mol, sorted(range(len(physical_ids)), key=physical_ids.__getitem__)
    )
    for i, atom in enumerate(mol.GetAtoms()):
        assert atom.GetAtomMapNum() == i + 1
        atom.SetAtomMapNum(0)
        assert atom.GetTotalNumHs() == 0
    return mol


def mixed_rows(mol, focus, ports):
    """Count paths to parents with a positive closure and a labelled real child."""
    mixed = []
    todo = [(focus, start) for start in ports]
    while todo:
        path = todo.pop()
        neighbors = [
            atom
            for atom in mol.GetAtomWithIdx(path[-1]).GetNeighbors()
            if atom.GetIdx() != path[-2]
        ]
        closes = any(atom.GetIdx() in path for atom in neighbors)
        enriched = any(
            atom.GetIsotope() != 0 and atom.GetIdx() not in path for atom in neighbors
        )
        if closes and enriched:
            mixed.append(path)
        todo.extend(
            (*path, a.GetIdx())
            for a in neighbors
            if a.GetAtomicNum() == 6 and a.GetIdx() not in path
        )
    return sorted(mixed, key=lambda p: (len(p), p))


def replay(rows):
    records = []
    for row in rows:
        mol = restore(row["mapped_derivative"])
        marks = {
            (a.GetAtomicNum(), a.GetIsotope()) for a in mol.GetAtoms() if a.GetIsotope()
        }
        assert marks and marks <= {(1, 2), (6, 13)}
        isotope_class = "D-containing" if (1, 2) in marks else "13C only"
        (axis,) = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        focus = int(row["end"])
        ports = tuple(
            b.GetOtherAtomIdx(focus)
            for b in mol.GetAtomWithIdx(focus).GetBonds()
            if b.GetIdx() != axis.GetIdx()
        )
        mixed = mixed_rows(mol, focus, ports)
        result = build(mol, axis.GetIdx(), focus, max_depth=16, max_atoms=100_000)
        assert result.ports == ports and result.no_mixed_child_row == (not mixed)
        probe = result.molecule
        center = probe.GetAtomWithIdx(0)
        assert center.GetChiralTag() == Chem.ChiralType.CHI_TETRAHEDRAL_CW
        if center.HasProp("_CIPCode"):
            center.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(
            probe, atomsToLabel=[0], maxRecursiveIterations=2_000_000
        )
        hand = center.GetProp("_CIPCode") if center.HasProp("_CIPCode") else None
        assert hand in ("R", "S", None)
        senior = None if hand is None else ports[int(hand == "S")]
        # Read the archived result only after making and classifying the reporter.
        expected = int(row["senior"])
        assert set(ports) == {int(row["carrier_a"]), int(row["carrier_b"])}
        agrees = expected == senior
        assert agrees, (row["skeleton"], focus, hand, senior, expected)
        records.append(
            (
                row["skeleton"],
                row["mapped_derivative"],
                focus,
                *ports,
                len(mixed),
                ",".join(map(str, mixed[0])) if mixed else "",
                probe.GetNumAtoms(),
                hand,
                senior,
                row["rule"],
                int(row["sphere"]),
                expected,
                agrees,
                isotope_class,
            )
        )
    return records


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=SOURCE)
    parser.add_argument("--tsv", type=Path)
    options = parser.parse_args()
    with options.source.open(newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    assert len(rows) == 452 and len({r["skeleton"] for r in rows}) == 226
    assert len({(r["skeleton"], r["end"]) for r in rows}) == 452
    assert set(Counter(r["skeleton"] for r in rows).values()) == {2}
    records = replay(rows)
    assert len(records) == 452 and len({r[0] for r in records}) == 226
    assert Counter(r[-1] for r in records) == {"13C only": 366, "D-containing": 86}
    if options.tsv:
        if options.tsv.exists() and options.tsv.samefile(options.source):
            raise ValueError("Export must differ from the source table")
        with options.tsv.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(records)
    counts = Counter((r[-1], r[5] == 0, r[10], r[-2]) for r in records)
    print(
        f"RDKit {rdBase.rdkitVersion}: {len(records)} isotope-labelled endpoints from 226 skeletons."
    )
    print("Isotope class, no mixed row, archived rule, agreement, count:")
    for key, count in sorted(counts.items()):
        print(*key, count)
    print("Largest reporter:", max(r[7] for r in records), "atoms")


if __name__ == "__main__":
    main()
