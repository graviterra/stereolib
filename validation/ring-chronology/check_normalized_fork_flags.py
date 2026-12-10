"""Challenge single-marker mirror recognition and check a two-flag repair."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_nested_tree_identity import add_markers, mirror, reporter
from check_nested_twin_forks import label, labelled, molecule, term
from check_two_ring_alkene_hands import read, stock_row


def flag(reference, other):
    checked = term(reference), term(other), 0
    dormant = term(reference), term(reference), 0
    return checked, dormant, 0


def normalized(a, b):
    fixed = flag((0,) * len(a), (1,) * len(a))
    mol, ends, sites = molecule(
        flag(a, b), fixed, second_pair=(flag(mirror(a), b), fixed)
    )
    forks = [sites[key] for key in ("L", "LF", "R", "RF")]
    return add_markers(mol, ends, forks, favour_right=False)


def reading(frame, expected, sphere, stream, name):
    mol, ends, forks, markers = frame
    axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
    lab = labelled(mol)
    actual = label(lab.GetBondWithIdx(axis))
    assert actual == expected, (name, actual, expected)
    answer = read(mol, bond_index=axis)
    assert (answer.descriptor, answer.ends[1].rule, answer.ends[1].sphere) == (
        actual,
        "4a",
        sphere,
    ), (name, answer)
    stock_row(stream, name, mol, ends, expected)
    return [label(lab.GetAtomWithIdx(v)) for v in (*forks, *markers)]


def check(stream):
    u = tuple(map(int, "00011000"))
    v = tuple(map(int, "00100100"))
    assert v not in (u, mirror(u))
    letters = reading(
        reporter(u, v, True), "E", 3, stream, "single-marker-false-positive"
    )
    assert letters == ["r", "r", None, "s"]
    tests = []
    for k in (1, 2):
        words = tuple(product((0, 1), repeat=k))
        tests.extend(product(words, repeat=2))
    for a in (u, mirror(u), v, tuple(map(int, "01010101"))):
        for b in dict.fromkeys((a, mirror(a), u, v)):
            tests.append((a, b))
    for i, (a, b) in enumerate(tests):
        related = b in (a, mirror(a))
        letters = reading(
            normalized(a, b),
            "E" if related else "Z",
            2 if related else 3,
            stream,
            f"two-flags-{i}",
        )
        assert letters[-2] in ("r", "s") and letters[-1] is None
        for letter, present in zip(
            letters[:4], (a != b, mirror(a) != b, True, True), strict=True
        ):
            assert letter in (("R", "S") if present else (None,))
    return len(tests)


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
    print(f"Reproduced one false positive and matched {count} two-flag comparisons.")
