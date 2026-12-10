"""Check branched stereochemical twigs against independently entered bond orders."""

import argparse
from contextlib import nullcontext
from io import StringIO
from itertools import product
from pathlib import Path

from check_twin_fork_order import kind
from check_two_ring_alkene_hands import CCW, CW, DOUBLE, SINGLE, ST, read, stock_row
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def molecule(left, right, opposite, reversed_twigs, cis, *, ring_size=10):
    if ring_size < 3:
        raise ValueError("A ring requires at least three carbons")
    mol = Chem.RWMol()

    def append(parent, z):
        child = mol.AddAtom(Chem.Atom(z))
        mol.AddBond(parent, child, SINGLE)
        return child

    partner = mol.AddAtom(Chem.Atom(6))
    cl = append(partner, 17)
    append(partner, 9)
    root = mol.AddAtom(Chem.Atom(6))
    mol.AddBond(partner, root, DOUBLE)
    ring = [root]
    for _ in range(ring_size - 1):
        ring.append(append(ring[-1], 6))
    mol.AddBond(ring[-1], root, SINGLE)
    forks = []
    for side, (reference, pair) in enumerate(
        zip((ring[1], ring[-1]), (left, right), strict=True)
    ):
        mol.GetAtomWithIdx(reference).SetChiralTag(CCW if side else CW)
        fork = append(reference, 6)
        forks.append(fork)
        if kind(pair):
            mol.GetAtomWithIdx(fork).SetChiralTag(CCW if side and opposite else CW)
        for slot, word in enumerate(pair):
            reverse = (2 * side + slot) in reversed_twigs
            junction = append(fork, 6)
            # Swap the daughter BONDS (not just their atom indices), and
            # transpose the junction's local tetrahedral frame once.
            mol.GetAtomWithIdx(junction).SetChiralTag(
                CW if bool(word[0]) ^ reverse else CCW
            )
            for branch in (1, 0) if reverse else (0, 1):
                daughter = append(junction, 6)
                for halogen in ((9, 17), (35, 53))[branch]:
                    append(daughter, halogen)
                mol.GetAtomWithIdx(daughter).SetChiralTag(
                    CW if word[1 + branch] else CCW
                )
    axis = mol.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(cl, ring[1])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(mol)
    return mol.GetMol(), (partner, root), forks


def check(stream, public):
    axes = atoms = 0
    counts = {}
    for u in product((0, 1), repeat=3):
        complement = tuple(1 - b for b in u)
        mixed = (u[0], 1 - u[1], u[2])
        # Change the parent alone, or either same-sphere daughter alone, to
        # make a mixed pair. This distinguishes branching from linear words.
        other = ((1 - u[0], u[1], u[2]), mixed, (u[0], u[1], 1 - u[2]))
        p = (u, complement)
        cases = [
            (p, p, False, "tie"),
            (p, p, True, "4c"),
            ((u, u), p, False, "4a"),
            (p, (u, u), False, "4a"),
        ]
        for word in other:
            cases.extend((((u, word), p, False, "4a"), (p, (u, word), False, "4a")))
        for left, right, opposite, rule in cases:
            for cis in (True, False):
                canonical = None
                fixed_labels = None
                for reverse in ((), (0, 3), (1, 2), (0, 1, 2, 3)):
                    mol, ends, forks = molecule(left, right, opposite, reverse, cis)
                    axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
                    labelled = Chem.Mol(mol)
                    rdCIPLabeler.AssignCIPLabels(labelled)
                    fork_labels = []
                    for node, pair in zip(forks, (left, right), strict=True):
                        a = labelled.GetAtomWithIdx(node)
                        letter = (
                            a.GetProp("_CIPCode") if a.HasProp("_CIPCode") else None
                        )
                        assert letter in ((None,), ("r", "s"), ("R", "S"))[kind(pair)]
                        fork_labels.append(letter)
                    if fixed_labels is None:
                        fixed_labels = fork_labels
                    assert fixed_labels == fork_labels
                    if rule == "tie":
                        expected = None
                    else:
                        if rule == "4a":
                            left_wins = kind(left) > kind(right)
                        else:
                            assert set(fork_labels) == {"r", "s"}
                            left_wins = fork_labels[0] == "r"
                        expected = "Z" if left_wins == cis else "E"
                    b = labelled.GetBondWithIdx(axis)
                    code = b.GetProp("_CIPCode") if b.HasProp("_CIPCode") else None
                    assert code == expected, (left, right, reverse, code, expected)
                    Chem.SetDoubleBondNeighborDirections(labelled)
                    key = Chem.MolToSmiles(labelled)
                    if canonical is None:
                        canonical = key
                    assert key == canonical, (rule, reverse)
                    case = f"branched-{rule}-{axes}"
                    if public:
                        result = read(mol, bond_index=axis)
                        end = result.ends[1]
                        assert (result.descriptor, end.rule, end.sphere) == (
                            expected,
                            rule,
                            None if rule == "tie" else 2,
                        ), (case, result)
                    if stream is not None:
                        out = StringIO()
                        stock_row(out, case, mol, ends, expected)
                        row = out.getvalue()
                        stream.write(row)
                        fields = row.rstrip("\n").split("\t")
                        for node, letter in zip(forks, fork_labels, strict=True):
                            if letter:
                                print(
                                    f"{case}-atom{node}",
                                    *fields[1:5],
                                    node,
                                    letter,
                                    sep="\t",
                                    file=stream,
                                )
                    atoms += sum(x is not None for x in fork_labels)
                    axes += 1
                    counts[rule] = counts.get(rule, 0) + 1
    return axes, atoms, counts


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
        axes, atoms, counts = check(stream, not args.oracle_only)
    print(
        f"Matched {axes} branched-twig bond readings and {atoms} fork labels; rule counts {counts}."
    )
