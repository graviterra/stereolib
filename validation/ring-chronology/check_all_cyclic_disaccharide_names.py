"""Enumerate reciprocal O-linked aldohexopyranoses with all ten hands specified.

A residue letter gives its incoming acceptor locant and five local inversion
bits relative to alpha-D-glucopyranose. The least significant bit is C1.
Internal identifiers and the exported rows enumerate unordered pairs of letters.
"""

import argparse
import csv
import gzip
import io
from itertools import combinations_with_replacement, product
from pathlib import Path

from check_cyclic_glucan_names import Case, read_names
from check_glucopyranose_tree_cip import network_molecule
from mixed_cyclic_hexopyranose_name import mixed_cycle_name
from name_cyclic_aldose import name_cyclic_aldose
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler
from read_cyclic_polyol_name import read_name


def build_case(pair):
    slots = tuple(slot for slot, _ in pair)
    edges = [(1, 0, slots[0]), (0, 1, slots[1])]
    flips = [
        (i, j)
        for i, (_, mask) in enumerate(pair)
        for j in range(1, 6)
        if mask & (1 << (j - 1))
    ]
    mol, ids = network_molecule(2, edges, flips, ())
    rdCIPLabeler.AssignCIPLabels(mol)
    words = tuple(
        "".join(
            mol.GetAtomWithIdx(ids[i, 6 - j]).GetProp("_CIPCode") for j in range(1, 6)
        )
        for i in range(2)
    )
    name = mixed_cycle_name(slots, words)
    assert mixed_cycle_name(slots[::-1], words[::-1]) == name
    return Case("".join(map(str, slots)), "/".join(words), name, mol)


def mirror_graph(mol):
    mirror = Chem.Mol(mol)
    tagged = [
        a
        for a in mirror.GetAtoms()
        if a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
    ]
    assert len(tagged) == 10
    for atom in tagged:
        assert atom.InvertChirality()
    return mirror


def check(jar):
    letters = product((2, 3, 4, 6), range(32))
    pairs = list(combinations_with_replacement(letters, 2))
    assert len(pairs) == 8256
    indices = {pair: i for i, pair in enumerate(pairs)}
    expected_smiles = []
    reflected_smiles = []
    mirror_indices = []
    distinct_names = set()
    rows = []
    for offset in range(0, len(pairs), 1024):
        batch = pairs[offset : offset + 1024]
        cases = [build_case(pair) for pair in batch]
        observed = read_names(jar, cases)
        for i, (pair, case) in enumerate(zip(batch, cases, strict=True), offset):
            target = Chem.MolFromSmiles(observed[case.name])
            wanted = Chem.MolToSmiles(case.molecule)
            assert name_cyclic_aldose(wanted) == case.name, pair
            assert Chem.MolToSmiles(read_name(case.name)) == wanted, pair
            assert target is not None and Chem.MolToSmiles(target) == wanted, pair
            assert target.HasSubstructMatch(case.molecule, useChirality=True), pair
            assert case.name not in distinct_names, pair
            distinct_names.add(case.name)
            reflected = mirror_graph(target)
            partner = tuple(sorted((slot, mask ^ 31) for slot, mask in pair))
            j = indices[partner]
            assert target.HasSubstructMatch(reflected, useChirality=True) == (i == j), (
                pair
            )
            expected_smiles.append(wanted)
            reflected_smiles.append(Chem.MolToSmiles(reflected))
            mirror_indices.append(j)
            rows.append(
                (
                    i,
                    *pair[0],
                    *pair[1],
                    case.configuration,
                    case.name,
                    observed[case.name],
                    wanted,
                    j,
                )
            )
    assert len(set(expected_smiles)) == len(distinct_names) == 8256
    for i, j in enumerate(mirror_indices):
        assert mirror_indices[j] == i and reflected_smiles[i] == expected_smiles[j], (
            pairs[i]
        )
    assert sum(i == j for i, j in enumerate(mirror_indices)) == 64
    return rows


def write_table(path, rows):
    buffer = io.StringIO(newline="")
    writer = csv.writer(buffer, delimiter="\t", lineterminator="\n")
    writer.writerow(
        (
            "id_zero_based",
            "acceptor_1",
            "inversion_mask_1",
            "acceptor_2",
            "inversion_mask_2",
            "CIP_words",
            "name",
            "OPSIN_SMILES",
            "independent_canonical_SMILES",
            "mirror_id_zero_based",
        )
    )
    writer.writerows(rows)
    path.write_bytes(gzip.compress(buffer.getvalue().encode("utf-8"), mtime=0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", required=True, type=Path)
    parser.add_argument(
        "--export",
        type=Path,
        help="write the complete gzip-compressed TSV to this file",
    )
    args = parser.parse_args()
    rows = check(args.opsin_jar)
    if args.export:
        write_table(args.export, rows)
    print(
        f"OPSIN 2.10.0, RDKit {rdBase.rdkitVersion}: {len(rows):,} distinct names and "
        "matched stereographs. Raw SMILES naming and both name readers recovered every case. "
        "All mirror partners verified, 64 self-mirror and 4,096 enantiomer pairs."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this validation with assertions enabled.")
    main()
