"""Decode bridged opposite-donor ring alkenes from local balls."""

import argparse
import csv
from itertools import product
from pathlib import Path
from random import Random

from check_core_copy_diagonal import molecule, read
from check_core_copy_neighborhoods import ball_multiset
from rdkit import Chem
from rdkit.Chem import rdMolDescriptors


def ball_observations(tree):
    """Return the junction test and signed ray observations inside one card."""
    labels = []
    neighbors = []

    def unpack(node):
        label, children = node
        i = len(labels)
        labels.append(label)
        neighbors.append([])
        for (_, ring), here, there, child in children:
            j = unpack(child)
            neighbors[i].append((j, ring, there))
            neighbors[j].append((i, ring, here))
        return i

    unpack(tree)
    junction_lengths = set()
    phases = set()
    for start, label in enumerate(labels):
        if label[:3] != (6, 1, True) or not label[3]:
            continue
        # Start at a signed donor. A legal path stays on one side of the ring
        # boundary and all of its interior vertices are the matching methylenes.
        pending = [(j, start, 1, ring, slot) for j, ring, slot in neighbors[start]]
        while pending:
            i, parent, length, ring, slot = pending.pop()
            if ring and labels[i] == (6, 0, True, 0):
                assert slot in (1, 2)
                phases.add((length, label[3], slot))
            if not ring and labels[i] == (6, 1, False, 0):
                junction_lengths.add(length)
            if labels[i] == (6, 2, ring, 0):
                pending.extend(
                    (j, i, length + 1, ring, at_j)
                    for j, ring_edge, at_j in neighbors[i]
                    if j != parent and ring_edge == ring
                )
    return junction_lengths, phases


def path_limit(ring_size, mode):
    if ring_size < 8 or ring_size % 2 or mode not in ("full", "suppressed"):
        raise ValueError(
            "Expected an even ring size of at least eight and a core policy"
        )
    return (ring_size - 6) // 2 + int(mode == "suppressed")


def decode(bag, ring_size, mode):
    """Read only the default frames and cis geometry on b=1 at ceil(path_limit/2)."""
    limit = path_limit(ring_size, mode)
    short = any(
        length <= limit for ball in bag for length in ball_observations(ball)[0]
    )
    return "seqTrans" if short else "seqCis"


def decode_variable(bag, mode):
    """Read opposite frames and either geometry at ceil((p+1)/2), for any b>=1."""
    if mode not in ("full", "suppressed"):
        raise ValueError("Expected full or suppressed")
    observations = [ball_observations(ball) for ball in bag]
    phases = {phase for _, seen in observations for phase in seen}
    inward_lengths = {length for length, _, _ in phases}
    if not inward_lengths:
        return None
    if len(inward_lengths) != 1:
        raise ValueError("Inconsistent signed ray lengths")
    limit = inward_lengths.pop() - int(mode == "full")
    inward_wins = not any(
        length <= limit for lengths, _ in observations for length in lengths
    )
    # With [inward C, outward C, O, H] clockwise, the donor is R exactly
    # when inward wins. R selects this ray; S selects its opposite.
    results = set()
    for _, parity, slot in phases:
        donor_is_r = (parity == 1) == inward_wins
        this_ray_is_cis = slot == 1
        results.add("seqCis" if donor_is_r == this_ray_is_cis else "seqTrans")
    if len(results) != 1:
        raise ValueError(
            "Expected at least one signed ray and agreement of all observations"
        )
    return results.pop()


def numbered(p, q, tail, rng, *, bridge=1, mirror=False, cis=True):
    mol, _, _ = molecule(p, q, bridge, tail=tail, mirror=mirror, cis=cis)
    order = list(range(mol.GetNumAtoms()))
    rng.shuffle(order)
    return Chem.RenumberAtoms(mol, order)


def reader_descriptor(mol, mode):
    (axis,) = (b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
    return read(mol, bond_index=axis.GetIdx(), core_copies=mode).descriptor


def check(folder):
    folder.mkdir(exist_ok=True, parents=True)
    rng = Random(1749)
    with (
        (folder / "decoder-controls.tsv").open("w") as controls,
        (folder / "decoder-lower.tsv").open("w") as lower,
    ):
        out = csv.writer(controls, delimiter="\t", lineterminator="\n")
        pairs = csv.writer(lower, delimiter="\t", lineterminator="\n")
        out.writerow(
            ("p", "q", "tail", "ring_size", "mode", "radius", "decoded", "reader")
        )
        pairs.writerow(
            (
                "p",
                "mode",
                "radius",
                "q_short",
                "q_long",
                "tail_short",
                "tail_long",
                "formula",
                "common_ball_types",
                "decoded_short",
                "decoded_long",
                "reader_short",
                "reader_long",
            )
        )
        for p in range(1, 7):
            for q in range(max(0, p - 2), p + 3):
                for tail in (1, 3):
                    mol = numbered(p, q, tail, rng)
                    (ring,) = mol.GetRingInfo().AtomRings()
                    for mode in ("full", "suppressed"):
                        radius = (path_limit(len(ring), mode) + 1) // 2
                        result = decode(ball_multiset(mol, radius), len(ring), mode)
                        reference = reader_descriptor(mol, mode)
                        expected = (
                            "seqTrans"
                            if q < p or (q == p and mode == "suppressed")
                            else "seqCis"
                        )
                        assert result == reference == expected, (p, q, tail, mode)
                        out.writerow(
                            (p, q, tail, len(ring), mode, radius, result, reference)
                        )

            for mode in ("full", "suppressed"):
                ring_size = 2 * p + 6
                limit = path_limit(ring_size, mode)
                radius = (limit + 1) // 2
                short_q, long_q = limit - 1, limit + 1
                long_tail = 2 * radius + 1
                short_tail = long_tail + 1
                short = numbered(p, short_q, short_tail, rng)
                long = numbered(p, long_q, long_tail, rng)
                formula = rdMolDescriptors.CalcMolFormula(short)
                assert formula == rdMolDescriptors.CalcMolFormula(long)
                lower_deck = ball_multiset(short, radius - 1)
                assert lower_deck == ball_multiset(long, radius - 1)
                results = [
                    decode(ball_multiset(mol, radius), ring_size, mode)
                    for mol in (short, long)
                ]
                references = [reader_descriptor(mol, mode) for mol in (short, long)]
                assert results == references == ["seqTrans", "seqCis"]
                pairs.writerow(
                    (
                        p,
                        mode,
                        radius - 1,
                        short_q,
                        long_q,
                        short_tail,
                        long_tail,
                        formula,
                        len(lower_deck),
                        *results,
                        *references,
                    )
                )


def check_variable(folder):
    rng = Random(9427)
    constitutions = set()
    stereoisomers = set()
    with (folder / "decoder-variable.tsv").open("w") as output:
        rows = csv.writer(output, delimiter="\t", lineterminator="\n")
        rows.writerow(
            (
                "p",
                "q",
                "bridge",
                "mirror",
                "cis",
                "mode",
                "radius",
                "decoded",
                "reader",
                "reader_canonical_redraw",
                "canonical_deck_equal",
                "opposite_geometry_equal_below",
            )
        )
        for p, bridge in product(range(7), (1, 2, 5)):
            radius = (p + 2) // 2
            for q, mirror in product(range(max(0, p - 2), p + 3), (False, True)):
                controls = {}
                for cis in (False, True):
                    mol = numbered(p, q, 2, rng, bridge=bridge, mirror=mirror, cis=cis)
                    deck = ball_multiset(mol, radius)
                    Chem.SetDoubleBondNeighborDirections(mol)
                    redraw = Chem.MolFromSmiles(Chem.MolToSmiles(mol))
                    assert ball_multiset(redraw, radius) == deck
                    constitution = Chem.MolToSmiles(mol, isomericSmiles=False)
                    constitutions.add(constitution)
                    stereoisomers.add(Chem.MolToSmiles(mol))
                    lower_deck = ball_multiset(mol, radius - 1)
                    outcomes = {}
                    for mode in ("full", "suppressed"):
                        assert decode_variable(lower_deck, mode) is None
                        result = decode_variable(deck, mode)
                        reference = reader_descriptor(mol, mode)
                        redrawn_reference = reader_descriptor(redraw, mode)
                        assert result == reference == redrawn_reference, (
                            p,
                            q,
                            bridge,
                            mirror,
                            cis,
                            mode,
                        )
                        outcomes[mode] = (result, reference, redrawn_reference)
                    controls[cis] = (
                        constitution,
                        lower_deck,
                        outcomes,
                    )
                assert controls[False][:2] == controls[True][:2]
                for mode in ("full", "suppressed"):
                    assert controls[False][2][mode][0] != controls[True][2][mode][0]
                    for cis in (False, True):
                        rows.writerow(
                            (
                                p,
                                q,
                                bridge,
                                mirror,
                                cis,
                                mode,
                                radius,
                                *controls[cis][2][mode],
                                True,
                                True,
                            )
                        )

    assert len(constitutions) == 96 and len(stereoisomers) == 192


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    output = parser.parse_args().output
    check(output)
    check_variable(output)
