"""Read back whole stereographs for glucans with ordinary and anomeric–anomeric links."""

import argparse
import csv
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

from check_glucan_external_records import local, neigh, sugar_rings
from check_glucopyranose_tree_cip import MONOMER, network_molecule
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdMolDescriptors


@dataclass(frozen=True)
class Case:
    name: str
    hands: str
    edges: tuple[tuple[int, int, int], ...]
    self_mirror: bool
    trehalose: bool = False


def molecule(case: Case) -> tuple[Chem.Mol, list[int]]:
    """Build alpha-D/L residues. Return C1 identifiers for a local hand readback."""
    inversions = [
        (r, j) for r, h in enumerate(case.hands) if h == "L" for j in range(1, 6)
    ]
    mol, ids = network_molecule(len(case.hands), case.edges, inversions, ())
    anomers = [ids[r, 5] for r in range(len(case.hands))]
    if case.trehalose:
        # Replace the final O1 neighbour of the second C1 with the first O1.
        edited = Chem.RWMol(mol)
        leaving = ids[1, 7]
        assert edited.GetAtomWithIdx(anomers[1]).GetNeighbors()[-1].GetIdx() == leaving
        edited.AddBond(anomers[1], ids[0, 7], Chem.BondType.SINGLE)
        edited.RemoveAtom(leaving)
        mol = edited.GetMol()
        Chem.SanitizeMol(mol)
        anomers = [i - (i > leaving) for i in anomers]
    return mol, anomers


def inverted(mol: Chem.Mol) -> Chem.Mol:
    result = Chem.Mol(mol)
    for atom in result.GetAtoms():
        if atom.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED:
            assert atom.InvertChirality()
    return result


def labels(mol: Chem.Mol) -> dict[int, str]:
    for atom in mol.GetAtoms():
        if atom.HasProp("_CIPCode"):
            atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return {
        a.GetIdx(): a.GetProp("_CIPCode")
        for a in mol.GetAtoms()
        if a.HasProp("_CIPCode")
    }


def check(case: Case) -> tuple[str, ...]:
    mol, anomers = molecule(case)
    rows = {r[1]: r for r in sugar_rings(mol)}
    assert rows.keys() == set(anomers)
    base = Chem.MolFromSmiles(MONOMER)
    (row,) = sugar_rings(base)
    d_fingerprint = tuple(local(base, row, j) for j in range(1, 6))
    for h, c1 in zip(case.hands, anomers, strict=True):
        expected = tuple(v if h == "D" else -v for v in d_fingerprint)
        assert tuple(local(mol, rows[c1], j) for j in range(1, 6)) == expected

    mirror = inverted(mol)
    hands, reflected = labels(mol), labels(mirror)
    assert hands.keys() == {a for r in rows.values() for a in r[1:6]}
    assert reflected == {a: {"R": "S", "S": "R"}[v] for a, v in hands.items()}
    smi, reflected_smi = (Chem.MolToSmiles(m) for m in (mol, mirror))
    order = list(reversed(range(mol.GetNumAtoms())))
    for target in (
        mirror,
        Chem.RenumberAtoms(mirror, order),
        Chem.MolFromSmiles(reflected_smi),
    ):
        assert (target.GetNumAtoms(), target.GetNumBonds()) == (
            mol.GetNumAtoms(),
            mol.GetNumBonds(),
        )
        assert target.HasSubstructMatch(mol)
        assert target.HasSubstructMatch(mol, useChirality=True) == case.self_mirror, (
            case.name
        )
        assert (Chem.MolToSmiles(target) == smi) == case.self_mirror
    if case.name == "trehalose-DD":
        # PubChem CID 7427 and BMRB bmse000125.
        assert Chem.MolToInchiKey(mol) == "HDTRYLNUVZCQOY-LIZSDCNHSA-N"
    return (
        case.name,
        case.hands,
        rdMolDescriptors.CalcMolFormula(mol),
        str(len(hands)),
        str(int(case.self_mirror)),
        smi,
        reflected_smi,
    )


def shifts(word: str) -> set[int]:
    return {
        k
        for k in range(len(word))
        if all(c != word[(i + k) % len(word)] for i, c in enumerate(word))
    }


def cycle(anchors: str, branches: str) -> Case:
    n = len(anchors)
    edges = tuple((i, (i + 1) % n, 4) for i in range(n))
    if branches:
        assert len(branches) == n
        edges += tuple((n + i, i, 6) for i in range(n))
    shared = shifts(anchors) & (shifts(branches) if branches else set(range(n)))
    return Case(
        f"cycle-{anchors}-{branches or 'bare'}", anchors + branches, edges, bool(shared)
    )


def cycle_locants(mol: Chem.Mol, anomers: list[int]) -> list[tuple[int, ...]]:
    """Read O5, C1–C6, O1 (glycosidic), O2, O3 and O6 directly from each sugar ring."""
    rows = {row[1]: row for row in sugar_rings(mol)}
    locants = []
    for i, c1 in enumerate(anomers):
        row = rows[c1]
        oxygen_ids = []
        for position in (1, 2, 3, 6):
            (oxygen,) = set(neigh(mol, row[position])) - set(row)
            assert mol.GetAtomWithIdx(oxygen).GetAtomicNum() == 8
            oxygen_ids.append(oxygen)
        next_c4 = rows[anomers[(i + 1) % len(anomers)]][4]
        assert set(neigh(mol, oxygen_ids[0])) == {c1, next_c4}
        locants.append((*row, *oxygen_ids))
    assert sorted(i for row in locants for i in row) == list(range(mol.GetNumAtoms()))
    return locants


def all_cycle_matches(case: Case) -> list[tuple]:
    """Enumerate every full heavy-atom mirror map, then read the implied residue rotation."""
    mol, anomers = molecule(case)
    n = len(anomers)
    source = cycle_locants(mol, anomers)
    reverse = list(reversed(range(mol.GetNumAtoms())))
    target = Chem.RenumberAtoms(inverted(mol), reverse)
    target_locants = cycle_locants(target, [reverse[i] for i in anomers])
    target_anomers = {row[1]: i for i, row in enumerate(target_locants)}
    cap = 1000
    maps = target.GetSubstructMatches(
        mol, useChirality=True, uniquify=False, maxMatches=cap
    )
    assert len(maps) < cap
    records = []
    for mapping in maps:
        image = tuple(target_anomers[mapping[i]] for i in anomers)
        shift = image[0]
        assert image == tuple((i + shift) % n for i in range(n))
        for i, row in enumerate(source):
            assert tuple(mapping[a] for a in row) == target_locants[image[i]]
        # Follow the actual residue permutation until the first return to the anchor.
        orbit = {0}
        cursor = image[0]
        while cursor not in orbit:
            orbit.add(cursor)
            cursor = image[cursor]
        assert cursor == 0 and len(orbit) == n
        records.append(
            (
                case.name,
                n,
                mol.GetNumAtoms(),
                shift,
                len(orbit),
                ",".join(map(str, image)),
            )
        )
    assert sorted(row[3] for row in records) == list(range(1, n, 2))
    return sorted(records)


def large_controls() -> list[Case]:
    """Join two 31-residue full binary trees at their anomeric carbons."""
    edges = tuple(
        (2 * child + side, 2 * parent + side, slot)
        for parent in range(15)
        for child, slot in ((2 * parent + 1, 4), (2 * parent + 2, 6))
        for side in range(2)
    )
    hands = "".join("DL" if i % 2 == 0 else "LD" for i in range(31))
    # The O4 and O6 terminal children of node 7 on side zero have opposite hands.
    changed = list(hands)
    assert changed[30] != changed[32]
    changed[30], changed[32] = changed[32], changed[30]
    return [
        Case("branched-62-paired", hands, edges, True, True),
        Case("branched-62-leaf-swap", "".join(changed), edges, False, True),
        Case(
            "linear-64-balanced",
            "DL" * 32,
            tuple((i, i - 1, 4) for i in range(1, 64)),
            False,
        ),
    ]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    cases = [
        Case(f"trehalose-{w}", w, (), w[0] != w[1], True) for w in ("DD", "DL", "LL")
    ]
    # Two corresponding three-residue arms on each side of a trehalose core.
    edges = (
        (2, 0, 4),
        (3, 1, 4),
        (4, 0, 6),
        (5, 1, 6),
        (6, 2, 3),
        (7, 3, 3),
        (8, 4, 4),
        (9, 5, 4),
        (10, 6, 2),
        (11, 7, 2),
        (12, 8, 6),
        (13, 9, 6),
    )
    cases += [
        Case("branched-core-paired", "DL" * 7, edges, True, True),
        Case("branched-core-mismatch", "DL" * 5 + "DDLL", edges, False, True),
        Case(
            "linear-balanced",
            "DL" * 6,
            tuple((i, i - 1, 4) for i in range(1, 12)),
            False,
        ),
    ]
    powers = [cycle("DL" * (n // 2), "") for n in (4, 8, 16)]
    cases += powers + large_controls()
    balanced = [
        "".join("D" if i in d else "L" for i in range(4))
        for d in combinations(range(4), 2)
    ]
    cases += [cycle(a, b) for a in balanced for b in balanced]
    assert shifts("DLDL") == {1, 3} and shifts("DDLL") == {2}
    rows = [check(case) for case in cases]
    assert rows[0][-1] == rows[2][-2] and rows[0][-2] == rows[2][-1]
    mappings = [row for case in powers for row in all_cycle_matches(case)]
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        with (args.export / "molecular-readbacks.tsv").open(
            "w", encoding="utf-8", newline=""
        ) as stream:
            table = csv.writer(stream, delimiter="\t", lineterminator="\n")
            table.writerow(
                (
                    "case",
                    "residue_hands",
                    "formula",
                    "specified_centers",
                    "self_mirror",
                    "isomeric_smiles",
                    "mirror_isomeric_smiles",
                )
            )
            table.writerows(rows)
        with (args.export / "macrocycle-mirror-mappings.tsv").open(
            "w", encoding="utf-8", newline=""
        ) as stream:
            table = csv.writer(stream, delimiter="\t", lineterminator="\n")
            table.writerow(
                (
                    "case",
                    "residues",
                    "heavy_atoms",
                    "shift",
                    "permutation_order",
                    "image_of_each_residue_zero_based",
                )
            )
            table.writerows(mappings)
    print(
        f"RDKit {rdBase.rdkitVersion}: {len(rows)} stereographs, "
        f"{sum(c.self_mirror for c in cases[-36:])}/36 balanced decorated cycles self-mirror. "
        f"{len(mappings)} full mirror maps for cycles of size 4, 8, 16."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run this validation with assertions enabled.")
    main()
