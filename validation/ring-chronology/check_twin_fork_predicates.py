"""Two total E/Z predicates with one fork-frame calibration per reference word."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_twin_fork_order import molecule
from check_two_ring_alkene_hands import CCW, CW, read, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def calibrated_tags(word, other, spacer):
    # Only the known reference and its bitwise complement enter this calibration.
    pair = (word, other)
    mol, _, forks = molecule(pair, pair, spacer, (CW, CCW), matched_refs=True)
    rdCIPLabeler.AssignCIPLabels(mol)
    labels = tuple(mol.GetAtomWithIdx(i).GetProp("_CIPCode") for i in forks)
    assert set(labels) == {"r", "s"}
    # In the entered first-donor frame, the fork outranks the outward CH2
    # precisely when they are adjacent and that CH2 leads to another donor.
    left_cw = bool(word[0]) ^ (spacer == 0 and len(word) >= 2)
    assert left_cw == (labels[0] == "r"), (word, spacer, labels)
    return (CW, CCW) if left_cw else (CCW, CW)


def check(stream, public):
    calibrations = cases = complements = 0
    for size, spacer in ((1, 0), (2, 0), (3, 0), (4, 0), (16, 12)):
        if size == 16:
            words = (tuple(int(i % 3 != 0) for i in range(size)),)
        else:
            words = tuple(product((0, 1), repeat=size))
        for u in words:
            other = tuple(1 - b for b in u)
            tags = calibrated_tags(u, other, spacer)
            calibrations += 1
            if size == 16:
                tests = (u, other, (*u[:-1], 1 - u[-1]), (*other[:-1], 1 - other[-1]))
            else:
                tests = words
            for v, either, mirror in product(tests, (False, True), (False, True)):
                frames = tags[::-1] if either else tags
                mol, ends, forks = molecule(
                    (u, v), (u, other), spacer, frames, matched_refs=True, redundant=True
                )
                if mirror:
                    for a in mol.GetAtoms():
                        if a.GetChiralTag() in (CW, CCW):
                            a.InvertChirality()
                axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
                code = "E" if v == u or (either and v == other) else "Z"
                rule = "4c" if v == other else "4a"
                name = f"k{size}-u{''.join(map(str, u))}-v{''.join(map(str, v))}-either{int(either)}-mirror{int(mirror)}"
                labelled = Chem.Mol(mol)
                rdCIPLabeler.AssignCIPLabels(labelled)
                assert labelled.GetBondWithIdx(axis).GetProp("_CIPCode") == code, name
                if v == other:
                    labels = tuple(
                        labelled.GetAtomWithIdx(i).GetProp("_CIPCode") for i in forks
                    )
                    assert labels == (("s", "r") if either else ("r", "s")), (
                        name,
                        labels,
                    )
                    complements += 1
                if public:
                    result = read(mol, bond_index=axis)
                    assert (
                        result.descriptor,
                        result.ends[1].rule,
                        result.ends[1].sphere,
                    ) == (code, rule, 2), (name, result)
                stock_row(stream, name, mol, ends, code)
                cases += 1
    return calibrations, cases, complements


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    parser.add_argument("--oracle-only", action="store_true")
    args = parser.parse_args()
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        calibrations, cases, complements = check(stream, not args.oracle_only)
    print(
        f"{calibrations} reference calibrations, {cases} total-predicate readings, {complements} complementary-input Rule 4c cases."
    )
