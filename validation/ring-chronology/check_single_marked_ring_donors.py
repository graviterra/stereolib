"""Remove one geminal bromine pair from a matched, addressed pendant tree."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_addressed_ring_donors import molecule
from check_two_ring_alkene_hands import observed, read, stock_row
from rdkit import Chem


def keep_one_pair(mol, keep_left):
    # Each tree is appended as a whole, left first. Fork markers are single
    # bromines; only the two addressed tail carbons have two bromine neighbours.
    pairs = []
    for atom in mol.GetAtoms():
        br = [n.GetIdx() for n in atom.GetNeighbors() if n.GetAtomicNum() == 35]
        if len(br) == 2:
            pairs.append(br)
    assert len(pairs) == 2
    changed = Chem.RWMol(mol)
    for idx in sorted(pairs[1 if keep_left else 0], reverse=True):
        changed.RemoveAtom(idx)
    Chem.SanitizeMol(changed)
    return changed.GetMol()


def check(stream):
    count = 0
    for height, delay in ((1, 1), (2, 2), (2, 16), (3, 24)):
        leaves = 2**height
        for mask, address, cis in product(
            (0, 2**leaves - 1, 0xA6 % 2**leaves), (0, leaves - 1), (True, False)
        ):
            word = tuple((mask >> j) & 1 for j in range(leaves))
            marked, ends = molecule(height, delay, address, word, cis)
            for keep_left in (True, False):
                mol = keep_one_pair(marked, keep_left)
                axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
                expected = "Z" if keep_left == cis else "E"
                case = f"h{height}-L{delay}-w{mask}-a{address}-cis{int(cis)}-left{int(keep_left)}"
                result = read(mol, bond_index=axis)
                end = result.ends[1]
                assert (result.descriptor, end.rule, end.sphere) == (
                    expected,
                    "1a",
                    height + delay + 4,
                ), (case, result)
                assert observed(mol, axis) == expected, case
                stock_row(stream, case, mol, ends, expected)
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-centres", type=Path)
    args = parser.parse_args()
    with (
        args.export_centres.open("w")
        if args.export_centres
        else nullcontext() as stream
    ):
        count = check(stream)
    print(f"Matched {count} one-sided dibromo controls by Rule 1a.")
