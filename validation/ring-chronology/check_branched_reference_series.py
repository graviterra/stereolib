"""Replay the fixed Rule 4b fluorinated fork pair as the ring or alkyl tails grow."""

import argparse
from itertools import product
from pathlib import Path

from check_branched_reference_geometry import structure
from check_branched_twin_forks import molecule
from check_two_ring_alkene_hands import read, stock_row
from rdkit import Chem


def scaffold(size, family, opposite, cis):
    single = Chem.BondType.SINGLE
    if family == "alkyl":
        # The two methyl groups occupy positions 5 and 6 in this open host.
        mol, ends = structure(1, True, opposite, cis)
        graph = Chem.RWMol(mol)
        for atom in (5, 6):
            for _ in range(size - 1):
                nxt = graph.AddAtom(Chem.Atom(6))
                graph.AddBond(atom, nxt, single)
                atom = nxt
    else:
        mol, ends, forks = molecule(
            ((1, 1, 1), (1, 1, 0)),
            ((1, 0, 1), (1, 1, 0)),
            opposite,
            (),
            cis,
            ring_size=size,
        )
        graph = Chem.RWMol(mol)
        is_threshold = family == "threshold"
        assert is_threshold or family == "fork-F"
        for fork in forks:
            graph.AddBond(
                fork, graph.AddAtom(Chem.Atom(53 if is_threshold else 9)), single
            )
        if is_threshold:
            for atom in mol.GetAtomWithIdx(ends[1]).GetNeighbors():
                if atom.GetIdx() != ends[0]:
                    graph.AddBond(atom.GetIdx(), graph.AddAtom(Chem.Atom(9)), single)
    Chem.SanitizeMol(graph)
    rings = graph.GetRingInfo().AtomRings()
    assert tuple(map(len, rings)) == (() if family == "alkyl" else (size,))
    return graph.GetMol(), ends


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "output", type=Path, help="Physical frames for MixedRingOrderOracle"
    )
    parser.add_argument("--last", type=int, default=24)
    args = parser.parse_args()
    if not __debug__ or args.last < 6:
        raise ValueError("Enable assertions and select a final size of at least six")
    counts = {"alkyl": 0, "fork-F": 0, "threshold": 0}
    with args.output.open("w") as stream:
        for family, opposite, cis in product(counts, (False, True), (False, True)):
            first = {"alkyl": 1, "fork-F": 4, "threshold": 3}[family]
            for size in range(first, args.last + 1):
                mol, ends = scaffold(size, family, opposite, cis)
                right_wins = (
                    ((size == 3) != opposite) if family == "threshold" else True
                )
                expected = "E" if right_wins == cis else "Z"
                name = f"{family}-{size}-{int(opposite)}-{int(cis)}"
                if family != "alkyl":
                    actual = read(
                        mol, bond_index=mol.GetBondBetweenAtoms(*ends).GetIdx()
                    )
                    endpoint = next(e for e in actual.ends if e.atom == ends[1])
                    assert (actual.descriptor, endpoint.rule, endpoint.sphere) == (
                        expected,
                        "4b",
                        2 if opposite else 4,
                    ), (name, actual)
                stock_row(stream, name, mol, ends, expected)
                counts[family] += 1
    print(
        f"{counts['threshold']} threshold and {counts['fork-F']} fork-F public ring "
        f"assignments, plus {counts['alkyl']} open-chain comparison frames."
    )


if __name__ == "__main__":
    main()
