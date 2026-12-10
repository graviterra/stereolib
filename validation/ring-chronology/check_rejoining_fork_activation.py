"""Invert one pendant donor when the two rays of a tetrahedral focus rejoin."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path
from random import Random

from check_nested_twin_forks import label, labelled
from check_two_ring_alkene_hands import CCW, CW, SINGLE, stock_row
from polycyclic_alkene_priority import read_tetrahedral
from rdkit import Chem


def molecule(n, focus_cw, left_r, right_r, left_s, right_s):
    mol = Chem.RWMol()

    def append(parent, z):
        index = mol.AddAtom(Chem.Atom(z))
        if parent is not None:
            mol.AddBond(parent, index, SINGLE)
        return index

    for i in range(n):
        append(i - 1 if i else None, 6)
    mol.AddBond(n - 1, 0, SINGLE)
    leaves = []
    for side in (1, n - 1):
        child = append(side, 6)
        append(child, 9)
        append(child, 17)
        leaves.append(child)
    append(0, 9)
    sites = (0, 1, n - 1, *leaves)
    for site, bit in zip(
        sites, (focus_cw, left_r, not right_r, left_s, right_s), strict=True
    ):
        mol.GetAtomWithIdx(site).SetChiralTag(CW if bit else CCW)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), sites


def check(stream, public):
    total = strict = 0
    random = Random(9025)
    for n in (*range(3, 17), 31, 32, 63, 64):
        for focus_cw, left_r, right_r, left_s, right_s in product(
            (False, True), repeat=5
        ):
            mol, sites = molecule(n, focus_cw, left_r, right_r, left_s, right_s)
            shuffled = list(range(mol.GetNumAtoms()))
            random.shuffle(shuffled)
            for perm in (list(range(len(shuffled))), shuffled):
                graph = Chem.RenumberAtoms(mol, perm)
                ids = [perm.index(i) for i in sites]
                # Reference donor on each ray has the chosen near-ring hand.
                # The like pendant wins. F is senior to both ring carriers.
                like_left = left_s != left_r
                like_right = right_s != right_r
                if like_left != like_right:
                    rule, sphere, senior_left = "4b", 2, like_left
                elif left_r != right_r:
                    rule, sphere, senior_left = "5", 1, left_r
                else:
                    rule, sphere, senior_left = "tie", None, None
                expected = None
                if senior_left is not None:
                    expected = "R" if focus_cw == senior_left else "S"
                    if rule == "5":
                        expected = expected.lower()
                observed = labelled(graph)
                letters = [label(observed.GetAtomWithIdx(i)) for i in ids]
                assert letters == [
                    expected,
                    "R" if left_r else "S",
                    "R" if right_r else "S",
                    "S" if left_s else "R",
                    "S" if right_s else "R",
                ], (n, letters)
                if public:
                    decision = read_tetrahedral(graph, ids[0])
                    assert decision.descriptor == expected, (n, ids, expected, decision)
                    assert (decision.ring_rule, decision.ring_sphere) == (rule, sphere)
                if stream:
                    # stock_row accepts a one-atom focus as well as an endpoint pair.
                    stock_row(
                        stream, f"ring{n}-frame{total}", graph, (ids[0],), expected
                    )
                total += 1
                strict += rule == "4b"
    return total, strict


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
        total, strict = check(stream, not args.oracle_only)
    print(
        f"Matched {total} rejoining ring readings, including {strict} ordinary stereogenic focuses."
    )
