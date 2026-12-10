"""Isotope restoration on both formal pairings of every small marked skeleton."""

import argparse
import csv
from collections import Counter
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_alkene_pairing_search import census
from check_alkene_reference_cover import focus, records
from alkene_isotope_reference import isotope_reference
from alkene_pairing_action import analyze_pairing, verify_action


def symmetry_letter(derivative, bond, left, right, same):
    # With strict constitution/isotope priorities, an end exchange maps the
    # senior carrier onto the senior carrier. Its relation is the same even
    # if both chosen carriers are instead the junior ones.
    image = analyze_pairing(derivative, bond.GetIdx())
    letters = set()
    for act in image.actions:
        assert act.status != "unknown"
        if act.swap_ends and act.status == "witness":
            assert verify_action(derivative, bond.GetIdx(), act)
            mapped = act.image[left]
            assert mapped in image.ports[1]
            letters.add("Z" if same ^ (mapped != right) else "E")
    assert len(letters) <= 1
    return next(iter(letters), "")


def main(export):
    counts = Counter()
    rows = []

    def visit(mol):
        bond = focus(mol)
        ends = (bond.GetBeginAtom(), bond.GetEndAtom())
        ports = [tuple(a.GetIdx() for a in p.GetNeighbors() if a.GetIdx() != q.GetIdx())
                 for p, q in zip(ends, reversed(ends))]
        left, right = next((a, b) for a in ports[0] for b in ports[1] if a != b)
        bond.SetStereoAtoms(left, right)
        expected_marks = 1 if set(ports[0]).intersection(ports[1]) else 2
        parent = Chem.MolToSmiles(Chem.RemoveHs(mol))
        outcomes = []
        for same in (True, False):
            bond.SetStereo(Chem.BondStereo.STEREOCIS if same else Chem.BondStereo.STEREOTRANS)
            before = records(mol)
            reference = isotope_reference(mol, bond.GetIdx())
            assert records(mol) == records(reference.restore()) == before
            assert len(reference.substitutions) == expected_marks
            for a in ports[0]:
                for b in ports[1]:
                    assert reference.same_side(a, b) == (same ^ (a != left) ^ (b != right))
            letter = reference.reading.descriptor
            outcomes.append(letter)
            derivative = reference.derivative
            forced = symmetry_letter(derivative, bond, left, right, same)
            if forced:
                assert forced == letter
            independent = Chem.Mol(derivative)
            rdCIPLabeler.AssignCIPLabels(independent, bondsToLabel=[bond.GetIdx()])
            db = focus(independent)
            external = db.GetProp("_CIPCode") if db.HasProp("_CIPCode") else ""
            rows.append((parent, same, expected_marks, letter, external, forced))
        assert set(outcomes) == {"E", "Z"}
        counts[expected_marks] += 1

    census(visit)
    assert sum(counts.values()) == 226
    with export.open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(("skeleton", "references_cis", "direct_marks", "reader", "RDKit", "symmetry_forced"))
        writer.writerows(rows)
    print("direct marks and skeletons", sorted(counts.items()))
    print("formal drawings", len(rows), "RDKit differences", sum(r[3] != r[4] for r in rows),
          "forced by symmetry", sum(bool(r[5]) for r in rows),
          "RDKit differences in forced subset", sum(bool(r[5]) and r[5] != r[4] for r in rows))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, required=True)
    main(parser.parse_args().export)
