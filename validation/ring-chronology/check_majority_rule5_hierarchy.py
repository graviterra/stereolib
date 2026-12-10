"""Replay mirror arms where the Rule 4b majority loses the Rule 5 comparison."""

import argparse
import csv
from io import StringIO
from itertools import product
from pathlib import Path

from check_rule5_ladders import read, stock_labels, stock_row
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def arm(mirror: bool) -> str:
    """Construct a carbon tree with 13 R and 14 S donors, or its mirror."""

    def junction(a: str, b: str, c: str) -> str:
        return f"C({a})({b}){c}"

    def triplet(letters: str) -> str:
        # The carriers in SMILES order are parent carbon, F, Cl, implicit H.
        # Sorting them as Cl, F, carbon, H reverses the entered parity.
        return junction(
            *["[C@H](F)Cl" if (h == "R") != mirror else "[C@@H](F)Cl" for h in letters]
        )

    partial = junction(triplet("RRS"), triplet("SSS"), triplet("SSS"))
    complete = junction(*[triplet("RRR")] * 3)
    return junction(complete, partial, partial)


def check(output: Path, classpath: str | None) -> None:
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise ValueError("Use RDKit 2025.09.6 with assertions enabled")
    frames = StringIO()
    rows = {}
    for square, mirror, flip in product((False, True), repeat=3):
        left, right = arm(mirror), arm(not mirror)
        geometry = "\\" if flip else "/"
        if square:
            # Each entry carbon has two identical pendant trees and stays achiral.
            # The two other ring carbons are the focus and the opposite methylene.
            smiles = f"F/C(Cl)=C1{geometry}C({left})({left})CC1({right}){right}"
        else:
            smiles = f"F/C(Cl)=C({geometry}{left}){right}"
        mol = Chem.MolFromSmiles(smiles)
        axis = mol.GetBondBetweenAtoms(1, 3)
        entries = [
            a.GetIdx() for a in mol.GetAtomWithIdx(3).GetNeighbors() if a.GetIdx() != 1
        ]
        assert mol.GetAtomWithIdx(3).IsInRing() == square
        assert mol.GetAtomWithIdx(entries[1]).GetDegree() == 4
        # Both arms have a single majority reference and are exact mirrors, so
        # their Rule 4b words agree. Under Rule 5 each arm sorts R before S.
        # Only the unmirrored arm can start with nine R donors in one subtree.
        # All donors in that first differing generation have the same depth.
        expected = "e" if mirror != flip else "z"
        result = read(mol, bond_index=axis.GetIdx())
        end = next(side for side in result.ends if side.atom == 3)
        assert (end.rule, end.senior, end.sphere, result.descriptor) == (
            "5",
            entries[int(mirror)],
            4 + square,
            {"e": "seqTrans", "z": "seqCis"}[expected],
        ), (square, mirror, flip, end, result.descriptor)
        rdCIPLabeler.AssignCIPLabels(mol)
        observed = axis.GetProp("_CIPCode")
        assert observed == expected
        name = (
            f"{'square' if square else 'acyclic'}-mirror{int(mirror)}-flip{int(flip)}"
        )
        rows[name] = (end.sphere, result.descriptor, expected, observed)
        if classpath:
            stock_row(frames, name, mol, (1, 3), expected)
    stock = stock_labels(frames.getvalue(), classpath) if classpath else {}
    if classpath:
        assert stock == {name: row[2] for name, row in rows.items()}
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            ("case", "sphere", "public", "expected", "RDKit", "stock_Centres")
        )
        for name, row in rows.items():
            writer.writerow((name, *row, stock.get(name)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--classpath", help="Stock Centres, compiled adapter and Guava")
    args = parser.parse_args()
    check(args.output, args.classpath)
