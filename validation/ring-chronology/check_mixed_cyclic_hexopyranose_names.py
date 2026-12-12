"""Replay mixed-linkage names and recover the linkage inventory from simple cycles."""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random

from check_cyclic_glucan_names import Case, read_names
from check_glucopyranose_tree_cip import network_molecule
from mixed_cyclic_hexopyranose_name import mixed_cycle_name
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler
from read_cyclic_polyol_name import read_name


def cycle_sizes(mol):
    """Enumerate undirected simple cycles once, using their least vertex and orientation."""
    adjacent = [tuple(b.GetIdx() for b in a.GetNeighbors()) for a in mol.GetAtoms()]
    counts = Counter()
    for start, neighbors in enumerate(adjacent):
        for first in neighbors:
            if first <= start:
                continue
            stack = [(first, {start, first})]
            while stack:
                last, path = stack.pop()
                for nxt in adjacent[last]:
                    if nxt == start and last > first:
                        counts[len(path)] += 1
                    elif nxt > start and nxt not in path:
                        stack.append((nxt, path | {nxt}))
    return counts


def recover_slots(n, counts):
    """Use exact moments of the macros after subtracting the n residue hexagons."""
    macros = counts.copy()
    macros.subtract({6: n})
    assert min(macros.values()) >= 0 and sum(macros.values()) == 2**n
    mean = Fraction(sum(size * freq for size, freq in macros.items()), 2**n)
    variance = sum(freq * (size - mean) ** 2 for size, freq in macros.items()) / 2**n
    ties = macros[max(macros)].bit_length() - 1
    assert macros[max(macros)] == 2**ties
    six = mean - 5 * n
    two = (variance - n + ties) / 3
    return {2: two, 3: n - ties - six - two, 4: ties, 6: six}


def molecular_case(slots, rng, check_inventory, all_rotations=True):
    n = len(slots)
    edges = [((i - 1) % n, i, slot) for i, slot in enumerate(slots)]
    flips = [(i, j) for i in range(n) for j in range(1, 6) if rng.randrange(2)]
    mol, ids = network_molecule(n, edges, flips, ())
    rdCIPLabeler.AssignCIPLabels(mol)
    words = tuple(
        "".join(
            mol.GetAtomWithIdx(ids[i, 6 - j]).GetProp("_CIPCode") for j in range(1, 6)
        )
        for i in range(n)
    )
    name = mixed_cycle_name(slots, words)
    for k in range(1, n) if all_rotations else (1, n // 2):
        assert mixed_cycle_name(slots[k:] + slots[:k], words[k:] + words[:k]) == name
    if check_inventory:
        measured = recover_slots(n, cycle_sizes(mol))
        assert all(measured[s] == slots.count(s) for s in (2, 3, 4, 6))
    return Case("".join(map(str, slots)), "/".join(words), name, mol)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path, required=True)
    parser.add_argument("--export", type=Path, help="write TSV to this file")
    parser.add_argument(
        "--large-export", type=Path, help="write long-name graph readbacks"
    )
    args = parser.parse_args()
    rng = Random(321584)
    cases = [
        molecular_case(slots, rng, True)
        for n in (2, 3, 4)
        for slots in product((2, 3, 4, 6), repeat=n)
    ]
    for n in range(5, 17):
        for slots in ((6,) * n, tuple(rng.choice((2, 3, 4, 6)) for _ in range(n))):
            cases.append(molecular_case(slots, rng, False))
    observed = read_names(args.opsin_jar, cases)
    rows = []
    for case in cases:
        result = Chem.MolFromSmiles(observed[case.name])
        wanted = Chem.MolToSmiles(case.molecule)
        assert result is not None and Chem.MolToSmiles(result) == wanted, (
            case.label,
            case.name,
        )
        assert Chem.MolToSmiles(read_name(case.name)) == wanted
        rows.append(
            (case.label, case.configuration, case.name, wanted, observed[case.name])
        )
    if args.export:
        with args.export.open("w", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(
                (
                    "incoming_slots",
                    "local_CIP",
                    "name",
                    "expected_smiles",
                    "opsin_smiles",
                )
            )
            writer.writerows(rows)
    large_rows = []
    for n in (32, 64, 96):
        for slots in ((4,) * n, tuple(rng.choice((2, 3, 4, 6)) for _ in range(n))):
            case = molecular_case(slots, rng, False, all_rotations=False)
            wanted = Chem.MolToSmiles(case.molecule)
            parsed = read_name(case.name)
            assert Chem.MolToSmiles(parsed) == wanted
            large_rows.append((case.label, case.configuration, case.name, wanted))
    if args.large_export:
        with args.large_export.open("w", newline="") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(("incoming_slots", "local_CIP", "name", "decoded_smiles"))
            writer.writerows(large_rows)
    print(
        f"RDKit {rdBase.rdkitVersion}, OPSIN 2.10.0: {len(cases)} whole-stereograph "
        "readbacks, cyclic starting-point invariance, 336 linkage inventories "
        "recovered from independently enumerated simple cycles."
    )
    print(
        "Project name reader also recovered all 360 short stereographs and six "
        "32-, 64- or 96-residue structures from the printed names."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable comparisons")
    main()
