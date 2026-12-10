"""Replay fixed-composition hydrocarbon priorities on chains and ordered binary trees.

Run with RDKit installed and assertions enabled. Use --tsv PATH to save the
specified SMILES, formula, Rule 1 observations and intact alkene assignments.
"""

import argparse
import csv
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from polycyclic_alkene_priority import read

CAPS = ("C(CCC1CC1)(CCC1CC1)CCC1CC1", "C12CCC(CC1)CC2")
FIELDS = (
    "layout",
    "lower_word",
    "higher_word",
    "smiles",
    "formula",
    "rule_1a",
    "ring_flags_only",
    "sphere_origin_histograms",
    "senior_word",
    "rule",
    "sphere",
    "descriptor",
    "origin_blind_result",
)


def chain(word, heavy=False):
    units = []
    for index, bit in enumerate(word):
        methine = "[13CH]" if heavy and index == 0 else "C"
        units.append(f"{methine}({CAPS[bit]})")
    return "".join(units) + "C"


def fork(word, heavy=False):
    if len(word) == 1:
        return CAPS[word[0]]
    half = len(word) // 2
    methine = "[13CH]" if heavy else "C"
    senior, junior = fork(word[:half]), fork(word[half:])
    return f"{methine}(C(C){senior})C{junior}"


def ring_flag_tree(mol, path, origins):
    """Exact element tree retaining a ring/non-ring flag on every occurrence."""
    atom = mol.GetAtomWithIdx(path[-1])
    children = []
    for bond in atom.GetBonds():
        child = bond.GetOtherAtom(atom)
        vertex = child.GetIdx()
        if vertex == path[-2]:
            continue
        assert bond.GetBondType() == Chem.BondType.SINGLE
        if vertex in path:
            origins[len(path), path.index(vertex)] += 1
            children.append((child.GetAtomicNum(), True, ()))
        else:
            children.append(ring_flag_tree(mol, (*path, vertex), origins))
    return atom.GetAtomicNum(), False, tuple(sorted(children))


def check_pair(layout, lower, higher, slash, heavy):
    arm = fork if layout == "fork" else chain
    low_text = arm(lower, heavy)
    smiles = f"C/C=C({slash}{low_text}){arm(higher)}"
    mol = Chem.MolFromSmiles(smiles)
    assert mol is not None
    focus, low = 2, 3
    (high,) = [
        a.GetIdx()
        for a in mol.GetAtomWithIdx(focus).GetNeighbors()
        if a.GetIdx() not in (1, low)
    ]
    hydrogenated = Chem.AddHs(mol)
    low_origins, high_origins = Counter(), Counter()
    low_tree = ring_flag_tree(hydrogenated, (focus, low), low_origins)
    high_tree = ring_flag_tree(hydrogenated, (focus, high), high_origins)
    assert low_tree == high_tree
    histogram_tie = low_origins == high_origins
    assert histogram_tie == (layout == "fork")
    assert mol.GetAtomWithIdx(low).GetIsotope() == (13 if heavy else 0)
    assert mol.GetAtomWithIdx(high).GetIsotope() == 0
    # After equal flag trees, a mass comparison would see the alpha label first.
    blind = ("E" if slash == "/" else "Z") if heavy else "tie"
    expected = "Z" if slash == "/" else "E"
    assert expected != blind
    first = next(
        i
        for i, bits in enumerate(zip(lower, higher, strict=True))
        if bits[0] != bits[1]
    )
    height = len(lower).bit_length() - 1
    sphere = (7 + 2 * height) if layout == "fork" else (8 + first)
    if layout == "fork":
        leaves = len(lower)
        cage_count = sum(lower)
        assert low_origins == {
            (sphere, sphere - 6): 6 * cage_count,
            (sphere, sphere - 3): 6 * (leaves - cage_count),
        }
    assert (lower[first], higher[first]) == (0, 1)
    indices = list(range(mol.GetNumAtoms()))
    for order in (indices, Random(47).sample(indices, len(indices))):
        permuted = Chem.RenumberAtoms(mol, order)
        result = read(permuted)
        end = next(e for e in result.ends if order[e.atom] == focus)
        assert end.rule == "Centres-1b" and order[end.senior] == high
        assert end.sphere == sphere
        axis = permuted.GetBondBetweenAtoms(order.index(1), order.index(focus))
        if axis.HasProp("_CIPCode"):
            axis.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(permuted)
        assert axis.GetProp("_CIPCode") == result.descriptor == expected
    lower_word, higher_word = ("".join(map(str, w)) for w in (lower, higher))
    size, weight = len(lower), sum(lower)
    if layout == "fork":
        carbon, hydrogen = 40 * size - 16 * weight - 5, 68 * size - 28 * weight - 10
    else:
        carbon, hydrogen = 34 * size - 16 * weight + 5, 56 * size - 28 * weight + 10
    formula = rdMolDescriptors.CalcMolFormula(mol, separateIsotopes=True)
    expected_carbon = f"C{carbon - 1}[13C]" if heavy else f"C{carbon}"
    assert formula == f"{expected_carbon}H{hydrogen}"
    return (
        layout,
        lower_word,
        higher_word,
        smiles,
        formula,
        "tie",
        "tie",
        "tie" if histogram_tie else "different",
        higher_word,
        "Centres-1b",
        sphere,
        expected,
        blind,
    )


def run():
    records = []
    for layout, length in (
        ("chain", 2),
        ("chain", 3),
        ("chain", 4),
        ("fork", 2),
        ("fork", 4),
        ("fork", 8),
    ):
        arm = fork if layout == "fork" else chain
        words = list(product((0, 1), repeat=length))
        if length == 8:
            # Exercise the leftmost, innermost and rightmost possible changes.
            words = [
                tuple(map(int, w))
                for w in ("00001111", "00010111", "11100001", "11100010", "11110000")
            ]
            words.sort()
        for low, high in combinations(words, 2):
            if sum(low) != sum(high):
                continue
            # Cap each isolated arm with methyl to measure its unmarked formula.
            formulas = [
                rdMolDescriptors.CalcMolFormula(Chem.MolFromSmiles("C" + arm(w)))
                for w in (low, high)
            ]
            assert formulas[0] == formulas[1]
            for slash, heavy in product(("/", "\\"), (False, True)):
                records.append(check_pair(layout, low, high, slash, heavy))
    return records


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tsv", type=Path, help="save all replayed SMILES and results")
    opts = parser.parse_args()
    records = run()
    if opts.tsv:
        with opts.tsv.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(FIELDS)
            writer.writerows(records)
    counts = Counter((row[0], row[10]) for row in records)
    print(
        f"RDKit {rdBase.rdkitVersion}: {len(records)} specified alkenes in two atom numberings."
    )
    print("Deciding spheres:", dict(sorted(counts.items())))
    print(
        "Origin-blind reading:",
        dict(sorted(Counter(row[-1] for row in records).items())),
    )


if __name__ == "__main__":
    main()
