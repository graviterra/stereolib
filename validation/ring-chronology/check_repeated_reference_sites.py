"""Trace two opposite first-reference hands at every CH(F) in a bicyclic ligand."""

import argparse
import csv
import subprocess
import sys
from io import StringIO
from itertools import combinations, product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_occurrence_priority import directed_components, retained_tree
from check_two_ring_alkene_hands import stock_row
from polycyclic_alkene_priority import _compare
from reference_donor_order import (
    compare_reference_populations,
    first_reference_population,
)


def cage(first_ring, flips):
    # A neutral trigonal B joins two CH2 routes to the two bridgeheads B.
    # Two -CH2-CH(F)-CH2- bridges in turn connect those bridgeheads.
    a, b = ("@@" if flip else "@" for flip in flips)
    return f"B{first_ring}CB{first_ring + 1}C[C{a}H](F)CB(C{first_ring})C[C{b}H](F)C{first_ring + 1}"


def molecule(arms, cis):
    def arm(words):
        if len(words) == 1:
            return cage(1, words[0])
        a, b = words
        return f"CN(C{cage(1, a)})C{cage(1, b)}"

    mol = Chem.MolFromSmiles(f"ClC(F)=C({arm(arms[0])}){arm(arms[1])}")
    axis = mol.GetBondBetweenAtoms(1, 3)
    axis.SetStereoAtoms(0, 4)
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def trace(drawing, order, arms, full):
    # The low-level tree needs only adjacency, atomic numbers, and bond orders.
    # All atoms have natural isotopic composition. No admission changes are
    # needed in the public reader to inspect this boron connection table.
    mol = Chem.AddHs(drawing)
    z = [a.GetAtomicNum() for a in mol.GetAtoms()]
    adj = [tuple(w.GetIdx() for w in a.GetNeighbors()) for a in mol.GetAtoms()]
    assert all(len(adj[v]) == 3 for v, number in enumerate(z) if number == 5)
    entries = sorted(order[i] for i, number in enumerate(z) if number == 5)[::3]
    cage_count = len(arms[0])
    sphere = 5 if cage_count == 1 else 8
    partner, root = map(order.index, (1, 3))
    extras = {(root, partner): 1, (partner, root): 1}
    atoms, tree, real, marks, masses, depths, _ = retained_tree(
        root,
        z,
        adj,
        extras,
        [0] * len(z),
        {},
        5000,
        ValueError,
        core_partner=partner if full else None,
    )
    facing, _, branches, labels, origins, _ = directed_components(
        atoms, tree, marks, masses, z
    )
    height = 2 * max(depths)
    constit = _compare(labels, [0] * len(labels), branches, None, height)
    prior = _compare(labels, origins, branches, None, height)
    outward = {i: prior[facing[tree[i][0], i]] for i in range(1, len(tree))}
    children = [ns[1:] for ns in tree]
    hands = {}
    first = {}
    rank_paths = {}
    for i, v in enumerate(atoms):
        tag = mol.GetAtomWithIdx(v).GetChiralTag()
        if not real[i] or tag == Chem.ChiralType.CHI_UNSPECIFIED:
            continue
        ports = {atoms[j]: j for j in tree[i]}
        ranks = [constit[facing[i, ports[w]]] for w in adj[v]]
        assert len(set(ranks)) == 4
        odd = sum(a < b for a, b in combinations(ranks, 2)) % 2
        hands[i] = (tag == Chem.ChiralType.CHI_TETRAHEDRAL_CW) != odd
        assert depths[i] >= sphere
        if depths[i] != sphere:
            continue
        chain = [i]
        while tree[chain[-1]][0] != 0:
            chain.append(tree[chain[-1]][0])
        chain.reverse()
        site = order[v]
        entry, port = (order[atoms[q]] for q in chain[-5:-3])
        # On first arrival F ranks first, the inward CH2 second, the other
        # CH2 third, and H fourth. The other arrival exchanges the two CH2s.
        inward = atoms[tree[i][0]]
        assert sorted(adj[v], key=lambda w: ranks[adj[v].index(w)], reverse=True)[
            :2
        ] == [next(w for w in adj[v] if z[w] == 9), inward]
        first[entry, port, site] = hands[i]
        rank_paths.setdefault(order[atoms[chain[0]]], set()).add(
            tuple(outward[q] for q in chain)
        )
    assert all(len(paths) == 1 for paths in rank_paths.values())

    tops = []
    for v in sorted(rank_paths):
        (top,) = [i for i in tree[0] if atoms[i] == order.index(v) and real[i]]
        tops.append(top)
        pop = first_reference_population(top, children, outward, hands)
        count = 2 * cage_count
        assert (depths[top] + pop.depth, pop.r_count, pop.s_count) == (
            sphere,
            count,
            count,
        )
    for entry, (a, b) in zip(entries, (*arms[0], *arms[1]), strict=True):
        for port_number, port in enumerate((entry + 1, entry + 8)):
            for site, from_first_port in ((entry + 4, not a), (entry + 10, b)):
                assert first[entry, port, site] == (from_first_port ^ bool(port_number))
    assert len(tops) == 2 and len(first) == 4 * len(entries)
    comparison = compare_reference_populations(
        tops, atoms, tree, real, marks, z, depths, outward, hands
    )
    return comparison, first


def check_false_assignment(output, frames):
    # Exchanging the two entry rails reverses both tags of a cage. An
    # independent signed-graph match checks that the two inputs are the same
    # stereoisomer. The CH2-N arms have two copies of this cage apiece.
    a, b = (False, True), (True, False)
    fragments = [Chem.MolFromSmiles("C" + cage(1, word)) for word in (a, b)]
    assert fragments[0].HasSubstructMatch(fragments[1], useChirality=True)
    assert Chem.MolToSmiles(fragments[0]) == Chem.MolToSmiles(fragments[1])
    with output.with_suffix(".false-assignment.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "swapped",
                "mirror",
                "cis",
                "left_site_only",
                "right_site_only",
                "false_bond",
                "RDKit_bond",
                "SMILES",
            )
        )
        for swapped, mirror, cis in product((False, True), repeat=3):
            x, y = (b, a) if mirror else (a, b)
            arms = ((x, x), (x, y))
            if swapped:
                arms = arms[::-1]
            mol = molecule(arms, cis)
            order = list(range(mol.GetNumAtoms()))
            for full in (False, True):
                result, first = trace(mol, order, arms, full)
                assert result == ("tie", 0, None)
                # One legitimate tied parent order takes the lower-numbered
                # port of each cage first. Keep the first visit to each site.
                entries = sorted({entry for entry, _, _ in first})
                unique = [
                    "".join(
                        "R" if first[e, e + 1, site] else "S"
                        for e in group
                        for site in (e + 4, e + 10)
                    )
                    for group in (entries[:2], entries[2:])
                ]
                balanced = [text.count("R") == 2 for text in unique]
                assert balanced == [swapped, not swapped]
            false_bond = "Z" if cis != swapped else "E"
            oracle = Chem.Mol(mol)
            rdCIPLabeler.AssignCIPLabels(oracle)
            assert not oracle.GetBondBetweenAtoms(1, 3).HasProp("_CIPCode")
            writer.writerow(
                (swapped, mirror, cis, *unique, false_bond, "-", Chem.MolToSmiles(mol))
            )
            stock_row(frames, f"false-bond-{swapped}-{mirror}-{cis}", mol, (1, 3), "-")


def check(output, classpath):
    frames = StringIO()
    output.parent.mkdir(parents=True, exist_ok=True)
    with output.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "left_tags",
                "right_tags",
                "cis",
                "shuffle",
                "core",
                "left_lanes",
                "right_lanes",
                "comparison",
                "RDKit_bond",
                "SMILES",
            )
        )
        words = list(product((False, True), repeat=2))
        for left, right, cis, shuffle in product(
            words, words, (True, False), (False, True)
        ):
            arms = ((left,), (right,))
            mol = molecule(arms, cis)
            order = list(range(mol.GetNumAtoms()))
            if shuffle:
                Random(5305).shuffle(order)
            draw = Chem.RenumberAtoms(mol, order)
            axis = tuple(map(order.index, (1, 3)))
            homogeneous = [a != b for a, b in (left, right)]
            same = homogeneous[0] == homogeneous[1]
            expected = "-" if same else "Z" if homogeneous[0] == cis else "E"
            # Each CH(F) is a pseudoasymmetric atom when labelled in its own
            # molecular frame, even though its auxiliary occurrences are R/S.
            oracle = Chem.Mol(draw)
            assert all(
                item.specified == Chem.StereoSpecified.Specified
                for item in Chem.FindPotentialStereo(oracle)
            )
            rdCIPLabeler.AssignCIPLabels(oracle)
            labels = {}
            for entry, hom in zip((4, 17), homogeneous, strict=True):
                for site in (entry + 4, entry + 10):
                    idx = order.index(site)
                    labels[idx] = "r" if hom else "s"
                    assert oracle.GetAtomWithIdx(idx).GetProp("_CIPCode") == labels[idx]
            bond = oracle.GetBondBetweenAtoms(*axis)
            actual = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "-"
            assert actual == expected
            tags = [
                "".join("1" if bit else "0" for bit in word) for word in (left, right)
            ]
            for full in (False, True):
                result, first = trace(draw, order, arms, full)
                assert result == (("tie" if same else None), 0, None)
                lanes = [
                    "|".join(
                        "".join(
                            "R" if first[entry, port, site] else "S"
                            for site in (entry + 4, entry + 10)
                        )
                        for port in (entry + 1, entry + 8)
                    )
                    for entry in (4, 17)
                ]
                writer.writerow(
                    (
                        *tags,
                        cis,
                        shuffle,
                        "full" if full else "suppressed",
                        *lanes,
                        "tie" if same else "withheld",
                        actual,
                        Chem.MolToSmiles(draw),
                    )
                )
            # The unchanged adapter checks both the bond and four atom labels.
            row = StringIO()
            stock_row(row, f"{tags[0]}-{tags[1]}-{cis}-{shuffle}", draw, axis, expected)
            frames.write(
                row.getvalue().rstrip("\n")
                + "\t"
                + ",".join(f"{idx}:{label}" for idx, label in labels.items())
                + "\n"
            )
    check_false_assignment(output, frames)
    output.with_suffix(".stock-input.tsv").write_text(frames.getvalue())
    if classpath:
        subprocess.run(
            ["java", "-cp", classpath, "MixedRingOrderOracle"],
            input=frames.getvalue(),
            text=True,
            check=True,
        )
    print(
        f"144 retained-trace readings, 72 bond frames checked with RDKit {rdBase.rdkitVersion}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--classpath", help="Compiled stock Centres and MixedRingOrderOracle"
    )
    args = parser.parse_args()
    check(args.output, args.classpath)
