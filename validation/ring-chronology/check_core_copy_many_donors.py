"""Compare multi-donor ring mirrors with the independent RDKit CIP labeler."""

import argparse
import csv
from itertools import product
from pathlib import Path

from check_core_copy_diagonal import molecule as core_pair
from polycyclic_alkene_priority import read
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler


def molecule(count, bridge, mirror, cis, mismatch):
    """Cl/F alkene with opposed CH(Cl)–[CH(F)]n paths around its ring."""
    graph = Chem.RWMol()

    def append(parent, number, bond=Chem.BondType.SINGLE):
        child = graph.AddAtom(Chem.Atom(number))
        graph.AddBond(parent, child, bond)
        return child

    partner = graph.AddAtom(Chem.Atom(6))
    chlorine = append(partner, 17)
    append(partner, 9)
    root = append(partner, 6, Chem.BondType.DOUBLE)
    rays, tips = [], []
    for side in range(2):
        donor = append(root, 6)
        rays.append(donor)
        for depth in range(count):
            append(donor, 17 if depth == 0 else 9)
            child = append(donor, 6) if depth + 1 < count else None
            invert = mirror ^ bool(side) ^ (depth % 2 == 1)
            if mismatch and side and depth == count - 1:
                invert = not invert
            graph.GetAtomWithIdx(donor).SetChiralTag(
                Chem.ChiralType.CHI_TETRAHEDRAL_CCW
                if invert
                else Chem.ChiralType.CHI_TETRAHEDRAL_CW
            )
            if child is not None:
                donor = child
        tips.append(donor)
    tip = append(tips[0], 8)
    for _ in range(bridge):
        tip = append(tip, 6)
    tip = append(tip, 8)
    graph.AddBond(tip, tips[1], Chem.BondType.SINGLE)
    axis = graph.GetBondBetweenAtoms(partner, root)
    axis.SetStereoAtoms(chlorine, rays[0])
    axis.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SanitizeMol(graph)
    Chem.SetDoubleBondNeighborDirections(graph)
    return graph.GetMol(), root, rays, axis.GetIdx()


def convention_panel(rows, baseline):
    """Turn both terminal CH(Me)2 groups of a core-copy diagonal into CH(Me)Et."""
    for spacer, bridge, mirror, cis in product(
        (0, 1, 2), (1, 3), (False, True), (False, True)
    ):
        graph, ends, rays = core_pair(spacer, spacer, bridge, mirror, cis)
        mol = Chem.RWMol(graph)
        forks = [
            a
            for a in mol.GetAtoms()
            if a.GetTotalNumHs() == 1
            and a.GetChiralTag() == Chem.ChiralType.CHI_UNSPECIFIED
        ]
        assert len(forks) == 2
        for side, fork in enumerate(forks):
            methyl = next(a for a in fork.GetNeighbors() if a.GetTotalNumHs() == 3)
            mol.AddBond(
                methyl.GetIdx(), mol.AddAtom(Chem.Atom(6)), Chem.BondType.SINGLE
            )
            fork.SetChiralTag(
                Chem.ChiralType.CHI_TETRAHEDRAL_CCW
                if bool(side) ^ mirror
                else Chem.ChiralType.CHI_TETRAHEDRAL_CW
            )
        Chem.SanitizeMol(mol)
        Chem.SetDoubleBondNeighborDirections(mol)
        index = mol.GetBondBetweenAtoms(*ends).GetIdx()
        oracle = Chem.Mol(mol)
        rdCIPLabeler.AssignCIPLabels(oracle)
        wire = oracle.GetBondWithIdx(index).GetProp("_CIPCode")
        # At matched distance the focus-side expansion is [C,C,C] in full and
        # [C,C,0] in suppression. The methyl/ethyl fork exposes [C,C,H].
        # Thus the nearest first-arm donor is R in full and S in suppression
        # for the unmirrored input (inward, outward, O, H in its CW frame).
        full = "seqCis" if cis != mirror else "seqTrans"
        suppressed = "seqTrans" if full == "seqCis" else "seqCis"
        assert wire == {"seqCis": "z", "seqTrans": "e"}[suppressed]
        results = [
            read(mol, bond_index=index, core_copies=mode)
            for mode in ("full", "suppressed", "consensus")
        ]
        descriptors = [r.descriptor for r in results]
        rows.writerow(
            (
                "diagonal",
                4,
                bridge,
                mirror,
                cis,
                False,
                spacer + 1,
                "R" if mirror else "S",
                Chem.MolToSmiles(mol),
                wire,
                *descriptors,
            )
        )
        assert descriptors == ([None] * 3 if baseline else [full, suppressed, None])
        if not baseline:
            for result, senior in zip(
                results[:2], (rays[mirror], rays[not mirror]), strict=True
            ):
                end = next(e for e in result.ends if e.atom == ends[1])
                assert (end.rule, end.sphere, end.senior) == ("5", spacer + 1, senior)


def check(output, baseline):
    with output.open("w") as stream:
        rows = csv.writer(stream, delimiter="\t", lineterminator="\n")
        rows.writerow(
            (
                "family",
                "tags",
                "bridge",
                "mirror",
                "cis",
                "mismatch",
                "sphere",
                "first_hand_suppressed",
                "smiles",
                "rdkit",
                "full",
                "suppressed",
                "consensus",
            )
        )
        for count, bridge, mirror, cis, mismatch in product(
            (2, 3, 4), (1, 2, 4), (False, True), (False, True), (False, True)
        ):
            mol, root, rays, index = molecule(count, bridge, mirror, cis, mismatch)
            smiles = Chem.MolToSmiles(mol)
            oracle = Chem.Mol(mol)
            rdCIPLabeler.AssignCIPLabels(oracle)
            bond = oracle.GetBondWithIdx(index)
            wire = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else None
            # At the nearest donor the input order is [root, Cl, outward, H].
            # Outward [F,C,H] or [F,O,H] outranks root [C,C,C] (also suppressed [C,C,0]).
            # Priorities [3,1,2,4] have even parity. CW therefore gives R.
            hand = "S" if mirror else "R"
            assert oracle.GetAtomWithIdx(rays[0]).GetProp("_CIPCode") == hand
            expected = "seqCis" if cis == (hand == "R") else "seqTrans"
            results = [
                read(mol, bond_index=index, core_copies=mode)
                for mode in ("full", "suppressed", "consensus")
            ]
            descriptors = [r.descriptor for r in results]
            rows.writerow(
                (
                    "diether",
                    2 * count,
                    bridge,
                    mirror,
                    cis,
                    mismatch,
                    1,
                    hand,
                    smiles,
                    wire,
                    *descriptors,
                )
            )
            if not mismatch:
                assert wire == {"seqCis": "z", "seqTrans": "e"}[expected]
                if baseline:
                    assert descriptors == [None] * 3, (smiles, results)
                else:
                    assert descriptors == [expected] * 3, (smiles, results)
                    for result in results:
                        end = next(e for e in result.ends if e.atom == root)
                        assert (end.rule, end.sphere, end.senior) == (
                            "5",
                            1,
                            rays[mirror],
                        )
            else:
                assert wire in ("E", "Z")
                assert all(e.rule != "5" for r in results for e in r.ends)
        convention_panel(rows, baseline)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--baseline", action="store_true")
    args = parser.parse_args()
    check(args.output, args.baseline)
