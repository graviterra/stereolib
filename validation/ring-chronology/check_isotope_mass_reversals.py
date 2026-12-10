"""Check fresh Rule 2 comparisons and whole-molecule labels on paired five-membered rings.

Each ring contains a nitrogen. In the stock digraph its carbonyl (or imine)
carbon emits an oxygen (or nitrogen) duplicate with Rule 1a rank 12/2. Both
arms have that constitution. Only the first arm's methine carbon mass varies.
--centres-jar adds independent stock fresh-pair and whole-CDK reads to the
native Python comparison and RDKit whole-molecule assignment.
"""
import argparse
import csv
from itertools import product
import os
from pathlib import Path
import sys

from rdkit import rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_rule1a_reporter import from_smiles
from centres_isotope_order import compare_many
from check_isotope_serializations import whole_centres_labels
from fresh_isotope_priority import compare_carriers


FRAMES = ("/", "\\", "@", "@@")
LIGHT = ("Z", "E", "R", "S")
HEAVY = ("E", "Z", "S", "R")


def specimen(element, isotope, frame):
    methine = f"[{isotope}CH]" if isotope else "C"
    arm = f"C1=NC={methine}C1={element}"
    control = f"C1=NC=CC1={element}"
    if frame in ("/", "\\"):
        return f"C/C=C({frame}{arm}){control}", 2, (3, 9), ("bond", 1)
    return f"O[C{frame}H]({arm}){control}", 1, (2, 8), ("atom", 1)


def rdkit_label(mol, target):
    for obj in (*mol.GetAtoms(), *mol.GetBonds()):
        if obj.HasProp("_CIPCode"):
            obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    kind, index = target
    obj = mol.GetBondWithIdx(index) if kind == "bond" else mol.GetAtomWithIdx(index)
    return obj.GetProp("_CIPCode") if obj.HasProp("_CIPCode") else "-"


def check(centres_jar):
    rows, queries, targets = [], [], []
    for element, isotope, frame in product(("O", "N"), (0, 12, 13, 14), FRAMES):
        smiles, focus, ports, target = specimen(element, isotope, frame)
        mol = from_smiles(smiles)
        physical = compare_carriers(mol, focus, ports)
        alternative = compare_carriers(mol, focus, ports, effective_mass=True)
        expected_physical = -1 if isotope else 0
        expected_alternative = 1 if isotope >= 13 else expected_physical
        assert (physical.sign, physical.rule) == (expected_physical, "2" if isotope else None), smiles
        assert alternative.sign == expected_alternative, smiles
        if isotope >= 13:
            a, b = physical.first, physical.second
            assert (a.kind, a.isotope, b.kind, b.element, b.rank) == (
                "real", isotope, "bond", {"O": 8, "N": 7}[element], 6
            ), (smiles, physical)
        rd_label = rdkit_label(mol, target)
        geometry = FRAMES.index(frame)
        expected_stock = LIGHT[geometry] if isotope else "-"
        expected_rd = HEAVY[geometry] if isotope >= 13 else expected_stock
        assert rd_label == expected_rd, (smiles, rd_label)
        rows.append(dict(element=element, isotope=isotope or "natural", smiles=smiles,
                         frame=frame, focus=focus, port_A=ports[0], port_B=ports[1],
                         native_sign=physical.sign, deciding_rule=physical.rule or "tie",
                         effective_mass_sign=alternative.sign, rdkit_version=rdBase.rdkitVersion,
                         rdkit_label=rd_label, expected_stock_label=expected_stock))
        queries.append((mol, focus, ports))
        targets.append((smiles, *target))

    if centres_jar:
        orders = compare_many(queries, centres_jar=centres_jar)
        labels = whole_centres_labels(targets, centres_jar)
        for row, order, label in zip(rows, orders, labels, strict=True):
            assert (order.before, order.after) == (0, row["native_sign"]), (row, order)
            assert label == row["expected_stock_label"], (row, label)
            row.update(stock_before=order.before, stock_after=order.after, stock_label=label)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--centres-jar", type=Path, default=os.environ.get("CENTRES_JAR"))
    parser.add_argument("--output", type=Path, help="write source SMILES, pair signs and assignments as TSV")
    args = parser.parse_args()
    rows = check(args.centres_jar)
    if args.output:
        with args.output.open("w", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=rows[0], delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    if args.centres_jar:
        differences = sum(r["stock_label"] != r["rdkit_label"] for r in rows)
        print(f"{len(rows)} fresh pairs agreed with stock. Whole-molecule labels differed on {differences} inputs.")
    else:
        print(f"Checked {len(rows)} native pair comparisons and RDKit whole-molecule assignments.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
