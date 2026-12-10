"""Test competing ring and pendant donor pairs at the same alkene-root sphere."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_two_ring_alkene_hands import ST, observed, read, stock_row
from rdkit import Chem


def molecule(distance, halogen, hands, cis):
    near_left, pendant_left, far_left, far_right, near_right, pendant_right = (
        "@@" if bit else "@" for bit in hands
    )
    spacer = "C" * (distance - 2)
    smiles = (
        f"FC(Cl)=C1[C{near_left}H]({spacer}[C{pendant_left}H](F)Cl)"
        f"{spacer}[C{far_left}H]({halogen})C[C{far_right}H]({halogen})"
        f"{spacer}[C{near_right}H]({spacer}[C{pendant_right}H](F)Cl)1"
    )
    mol = Chem.MolFromSmiles(smiles)
    axis = mol.GetBondBetweenAtoms(1, 3)
    axis.SetStereoAtoms(2, 4)
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    return mol


def competing_pairs():
    # Invert both distal hands of the selected kind, leaving the reference
    # donors alone. Each pair produces the opposite like/unlike ordering.
    for flip_pendant, flip_ring in product((False, True), repeat=2):
        hands = (False, flip_pendant, flip_ring, flip_ring, True, not flip_pendant)
        yield hands, (flip_pendant, flip_ring)


def check(stream, public):
    count = strict = 0
    probe = dict(competing_pairs())
    for distance, halogen in product((3, 4, 7, 12), ("F", "I")):
        panel = product((False, True), repeat=6) if distance == 4 else probe
        for hands, cis in product(panel, (True, False)):
            mol = molecule(distance, halogen, hands, cis)
            ids = list(range(mol.GetNumAtoms()))
            for repetition, permutation in enumerate((ids, ids[::-1])):
                graph = Chem.RenumberAtoms(mol, permutation)
                ends = tuple(permutation.index(i) for i in (1, 3))
                axis = graph.GetBondBetweenAtoms(*ends).GetIdx()
                case = f"d{distance}-{halogen}-{''.join(str(int(h)) for h in hands)}-cis{int(cis)}-{repetition}"
                expected = observed(graph, axis)
                if hands in probe:
                    # The senior first-diverging branch is distinguished at
                    # sphere distance+1: [Cl,F,H] against [X,C,H].
                    flipped = probe[hands][0 if halogen == "F" else 1]
                    assert expected == ("Z" if flipped == cis else "E"), (
                        case,
                        expected,
                    )
                    strict += 1
                if public:
                    result = read(graph, bond_index=axis)
                    assert result.descriptor == {"z": "seqCis", "e": "seqTrans"}.get(
                        expected, expected
                    ), (case, result, expected)
                    if hands in probe:
                        assert (result.ends[1].rule, result.ends[1].sphere) == (
                            "4b",
                            distance,
                        ), (case, result)
                stock_row(stream, case, graph, ends, expected)
                count += 1
    return count, strict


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
        total, probes = check(stream, not args.oracle_only)
    if args.oracle_only:
        print(f"Collected {total} RDKit frames and matched {probes} priority-switch probes.")
    else:
        print(
            f"Matched {total} simultaneous-donor frames, including {probes} priority-switch probes."
        )
