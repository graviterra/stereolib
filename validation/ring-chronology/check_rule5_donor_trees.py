"""Replay equal, simultaneous Rule 5 donors on both sides of a ring alkene."""

import argparse
import csv
from itertools import product
from pathlib import Path

from check_core_copy_diagonal import CCW, CW, DOUBLE, SINGLE, ST, observed, read
from check_core_copy_guards import certificate
from rdkit import Chem


def molecule(height, bridge, left_r, cis):
    """Grow two complete binary trees of halogenated carbon donors on a ring."""
    graph = Chem.RWMol()

    def append(parent, z=6, bond=SINGLE):
        i = graph.AddAtom(Chem.Atom(z))
        graph.AddBond(parent, i, bond)
        return i

    partner = graph.AddAtom(Chem.Atom(6))
    chlorine = append(partner, 17)
    append(partner, 9)
    root = append(partner, 6, DOUBLE)
    rays = []
    oxygens = []
    leaves = []
    for side in (0, 1):
        fork = append(root)
        rays.append(fork)
        oxygens.append(append(fork, 8))
        level = [fork]
        for _ in range(height):
            level = [append(parent) for parent in level for _ in range(2)]
        for donor in level:
            append(donor, 9)
            append(donor, 17)
            # Written slots [parent, F, Cl, H] have ranks [3,2,1,4].
            graph.GetAtomWithIdx(donor).SetChiralTag(CCW if left_r != side else CW)
        leaves.append(level)
    tip = oxygens[0]
    for _ in range(bridge):
        tip = append(tip)
    graph.AddBond(tip, oxygens[1], SINGLE)
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, rays[0])
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    Chem.SanitizeMol(graph)
    return graph.GetMol(), (partner, root), tuple(rays), leaves


def replay(folder):
    folder.mkdir(parents=True, exist_ok=True)
    with (folder / "co-nearest.tsv").open("w") as stream:
        rows = csv.writer(stream, delimiter="\t", lineterminator="\n")
        rows.writerow(
            (
                "height",
                "bridge",
                "R_on_first",
                "Cl_cis_first",
                "donors_per_side",
                "sphere",
                "full",
                "suppressed",
                "consensus",
                "RDKit",
                "SMILES",
            )
        )
        for height, bridge, left_r, cis in product(
            (1, 2, 3, 4, 5), (1, 3), (False, True), (False, True)
        ):
            mol, ends, rays, leaves = molecule(height, bridge, left_r, cis)
            assert all(len(arm) == 2**height for arm in leaves)
            axis = mol.GetBondBetweenAtoms(*ends).GetIdx()
            expected = "seqCis" if left_r == cis else "seqTrans"
            readings = []
            for mode in ("full", "suppressed", "consensus"):
                reading = read(mol, bond_index=axis, core_copies=mode)
                claim = next(e for e in reading.ends if e.atom == ends[1])
                assert (claim.senior, claim.rule, claim.sphere) == (
                    rays[0 if left_r else 1],
                    "5",
                    height + 1,
                ), (height, bridge, left_r, cis, mode, claim)
                assert reading.descriptor == expected
                readings.append(reading.descriptor)
            oracle = observed(mol, axis)
            assert oracle == ("z" if left_r == cis else "e"), (height, oracle, expected)
            Chem.SetDoubleBondNeighborDirections(mol)
            smiles = Chem.MolToSmiles(mol)
            redrawn = Chem.MolFromSmiles(smiles)
            assert read(redrawn).descriptor == expected
            rows.writerow(
                (
                    height,
                    bridge,
                    left_r,
                    cis,
                    len(leaves[0]),
                    height + 1,
                    *readings,
                    oracle,
                    smiles,
                )
            )

    # The two children at this fork are enantiomorphic after one inversion.
    # A reflection between the two arms still exists, but equivalence of the
    # two children within a fork no longer certifies its missing configuration.
    for height in (1, 2, 3):
        mol, ends, rays, leaves = molecule(height, 1, True, True)
        for arm in leaves:
            mol.GetAtomWithIdx(arm[0]).InvertChirality()
        for mode in ("full", "suppressed", "consensus"):
            assert certificate(mol, ends, rays, mode) is None


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    replay(parser.parse_args().output)
