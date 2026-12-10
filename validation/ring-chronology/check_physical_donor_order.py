"""Two simultaneous and opposite Rule 4b differences on a bicyclic alkene."""

import argparse
import csv
from itertools import combinations, product
from pathlib import Path

from check_two_ring_alkene_hands import CCW, CW, DOUBLE, SINGLE, ST, observed, read
from rdkit import Chem


def forked_cycle(left_like_sulfur, same_reference, cis):
    graph = Chem.RWMol()

    def append(parent, number=6, bond=SINGLE):
        child = graph.AddAtom(Chem.Atom(number))
        graph.AddBond(parent, child, bond)
        return child

    partner = graph.AddAtom(Chem.Atom(6))
    chlorine = append(partner, 17)
    append(partner, 9)
    root = append(partner, 6, DOUBLE)
    rays = []
    distal = []
    hands = {}
    for side in (0, 1):
        first = append(root)
        rays.append(first)
        reference = not side or same_reference
        hands[first] = reference
        ends = []
        # Write O before S so discovery in insertion order gives the wrong side.
        for element in (8, 16):
            end = append(append(first, element))
            append(end, 9)
            like = left_like_sulfur ^ bool(side) ^ (element == 8)
            hands[end] = reference == like
            ends.append(end)
        distal.append(ends)
    for left, right in zip(*distal, strict=True):
        graph.AddBond(left, right, SINGLE)
    for atom, is_r in hands.items():
        site = graph.GetAtomWithIdx(atom)
        frame = [n.GetAtomicNum() for n in site.GetNeighbors()] + [1]
        assert len(set(frame)) == 4
        odd = sum(a < b for a, b in combinations(frame, 2)) % 2
        site.SetChiralTag(CW if is_r != odd else CCW)
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, rays[0])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(graph)
    Chem.SetDoubleBondNeighborDirections(graph)
    return graph.GetMol(), root, rays


def check(output):
    with output.open("w") as stream:
        rows = csv.writer(stream, delimiter="\t", lineterminator="\n")
        rows.writerow(
            (
                "left_sulfur_like",
                "same_reference",
                "Cl_cis_left",
                "descriptor",
                "RDKit",
                "SMILES",
            )
        )
        for like, same, cis in product((False, True), repeat=3):
            mol, root, rays = forked_cycle(like, same, cis)
            expected = "Z" if like == cis else "E"
            for mode in ("full", "suppressed", "consensus"):
                reading = read(mol, core_copies=mode)
                arm = next(e for e in reading.ends if e.atom == root)
                assert (reading.descriptor, arm.senior, arm.rule, arm.sphere) == (
                    expected,
                    rays[0 if like else 1],
                    "4b",
                    3,
                )
                assert (
                    arm.physical_exchange_atoms > 0 and arm.unfolded_occurrences is None
                )
            (axis,) = (b for b in mol.GetBonds() if b.GetBondType() == DOUBLE)
            oracle = observed(mol, axis.GetIdx())
            smiles = Chem.MolToSmiles(mol)
            assert read(Chem.MolFromSmiles(smiles)).descriptor == expected
            assert oracle == expected, (smiles, oracle, expected)
            rows.writerow((like, same, cis, expected, oracle, smiles))

    # A configured fragment on the opposite endpoint cannot decide F vs F.
    remote = Chem.MolFromSmiles(
        "CC1(C)[C@@H]2O[C@@H]3S[C@H](O[C@H]1S2)[C@@H](O)S[C@H]3OC=C(F)F"
    )
    ends = read(remote, max_states=100).ends
    assert [(end.rule, end.senior is None) for end in ends] == [
        ("1a", False),
        (None, True),
    ]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    check(parser.parse_args().output)
