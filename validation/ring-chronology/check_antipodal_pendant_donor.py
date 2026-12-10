"""Replay a fixed exocyclic alkene frame with a single shared pendant donor."""

import argparse
from contextlib import nullcontext
from itertools import product
from pathlib import Path

from check_two_ring_alkene_hands import CCW, CW, ST, observed, read, stock_row
from rdkit import Chem


def molecule(radius, spacers, ring_hand, pendant_hand, cis):
    arm = "C" * (radius - 1)
    mol = Chem.MolFromSmiles(f"FC(Cl)=C1{arm}C({'C' * spacers}C(F)Cl){arm}1")
    antipode = 3 + radius
    for index, hand in ((antipode, ring_hand), (antipode + 1 + spacers, pendant_hand)):
        mol.GetAtomWithIdx(index).SetChiralTag(hand)
    axis = mol.GetBondBetweenAtoms(1, 3)
    axis.SetStereoAtoms(2, 4)  # Cl at the exterior end and the first ring methylene.
    axis.SetStereo(ST.STEREOCIS if cis else ST.STEREOTRANS)
    return mol


def check_directional_smiles(public):
    original = Chem.GetUseLegacyStereoPerception()
    Chem.SetUseLegacyStereoPerception(False)
    try:
        for smiles, expected, sphere in (
            ("F/C(Cl)=C1/C[C@@H](C[C@@H](F)Cl)C1", "Z", 4),
            ("F/C(Cl)=C1/C[C@@H](CC[C@@H](F)Cl)C1", "E", 5),
            ("FC(Cl)=C1C[C@@H](C[C@@H](F)Cl)C1", None, None),
        ):
            mol = Chem.MolFromSmiles(smiles)
            axis = mol.GetBondBetweenAtoms(1, 3).GetIdx()
            assert observed(mol, axis) == expected, smiles
            if public:
                result = read(mol, bond_index=axis)
                assert result.descriptor == expected, (smiles, result)
                if expected:
                    assert (result.ends[1].rule, result.ends[1].sphere) == (
                        "4b",
                        sphere,
                    )
        if public:
            # A missing pendant hand falls outside the public donor certificate.
            mol = Chem.MolFromSmiles("F/C(Cl)=C1/C[C@@H](CC(F)Cl)C1")
            result = read(mol, bond_index=mol.GetBondBetweenAtoms(1, 3).GetIdx())
            assert result.descriptor is None and result.ends[1].senior is None, result
    finally:
        Chem.SetUseLegacyStereoPerception(original)


def check(stream, public):
    count = 0
    sizes = (
        (r, s)
        for r in range(2, 8)
        for s in sorted({0, 1, 2, r - 2, r - 1, r, r + 1, 8, 16, 32})
    )
    for radius, spacers in sizes:
        for ring, pendant, cis in product((CCW, CW), (CCW, CW), (False, True)):
            mol = molecule(radius, spacers, ring, pendant, cis)
            # In the specified neighbor order, crossing the exterior-partner
            # branch with the pendant branch changes the antipodal permutation.
            same = (ring == pendant) ^ (spacers >= radius) ^ (not cis)
            expected = "Z" if same else "E"
            ids = list(range(mol.GetNumAtoms()))
            for perm in (ids, ids[::-1]):
                graph = Chem.RenumberAtoms(mol, perm)
                ends = tuple(perm.index(i) for i in (1, 3))
                axis = graph.GetBondBetweenAtoms(*ends).GetIdx()
                case = f"radius{radius}-spacers{spacers}-r{int(ring == CW)}-p{int(pendant == CW)}-cis{int(cis)}-rep{count % 2}"
                assert observed(graph, axis) == expected, case
                if public:
                    result = read(graph, bond_index=axis)
                    assert result.descriptor == expected, (case, result, expected)
                    ring_end = result.ends[1]
                    assert (ring_end.rule, ring_end.sphere) == (
                        "4b",
                        radius + 1 + spacers,
                    ), (case, result)
                stock_row(stream, case, graph, ends, expected)
                count += 1
    return count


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
        rows = check(stream, not args.oracle_only)
    check_directional_smiles(not args.oracle_only)
    print(f"Matched {rows} physical bond readings and the directional SMILES controls.")
