"""Compare tied-reference ring ligands with explicit two-twig calculations and RDKit."""

import argparse
import csv
import subprocess
import sys
from io import StringIO
from itertools import product
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_first_arrival_forks import occurrence_hands
from check_two_ring_alkene_hands import stock_row
from polycyclic_alkene_priority import read


def twig(word):
    near, far = ("[C@H]" if hand == "R" else "[C@@H]" for hand in word)
    return f"{near}(F){far}(Cl)Br"


def amino(word):
    return f"N({twig(word[:2])}){twig(word[2:])}"


def triplets(word, distinguish=False):
    # Each quaternary carbon bears three constitutionally equal donors;
    # at least two are also equal including configuration.
    def group(letters, element):
        leaves = [
            ("[C@H]" if hand == "R" else "[C@@H]") + "(F)" + element for hand in letters
        ]
        return f"C({leaves[0]})({leaves[1]}){leaves[2]}"

    return f"N({group(word[:3], 'Br')}){group(word[3:], 'Cl' if distinguish else 'Br')}"


def molecule(left, right, cis=True, bridged=False):
    # The two exact copies of each amino group make each ring hub nonstereogenic.
    # An optional second ring adds donors with path-dependent auxiliary hands.
    middle = "CC(Br)(Br)[C@H]2CC[C@@H]2C(Br)(Br)C" if bridged else "C"
    mol = Chem.MolFromSmiles(f"ClC(F)=C1C({left})({left}){middle}C({right})({right})1")
    bond = mol.GetBondBetweenAtoms(1, 3)
    bond.SetStereoAtoms(0, 4)
    bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def prediction(left, right):
    """Two pairs per amine. Sort pairs by like near hand, then like distal hand."""

    def readings(word):
        pairs = (word[:2], word[2:])
        refs = {pair[0] for pair in pairs}
        words = {}
        for ref in refs:
            lanes = sorted([(a == ref, b == ref) for a, b in pairs], reverse=True)
            words[ref] = (*[a for a, _ in lanes], *[b for _, b in lanes])
        return words

    a, b = readings(left), readings(right)
    if len(a) != len(b):
        return "4b", 3, len(a) == 1
    for u, v in zip(
        sorted(a.values(), reverse=True), sorted(b.values(), reverse=True), strict=True
    ):
        if u != v:
            return "4b", 3 if u[:2] != v[:2] else 4, u > v
    if sorted((left[:2], left[2:])) == sorted((right[:2], right[2:])):
        return "tie", None, None
    if len(a) == 1:
        return "5", 3, "R" in a
    return "5", 4, a["R"] > b["R"]


def observe(mol, root, expected, cis, mode="consensus", *, rdkit_disagrees=False):
    rule, sphere, wins = expected
    desc = None
    if wins is not None:
        desc = (
            ("seqCis" if rule == "5" else "Z")
            if wins == cis
            else ("seqTrans" if rule == "5" else "E")
        )
    result = read(mol, core_copies=mode)
    end = next(e for e in result.ends if e.atom == root)
    assert (end.rule, end.sphere, result.descriptor) == (rule, sphere, desc), (
        expected,
        mode,
        result,
    )
    copy = Chem.Mol(mol)
    rdCIPLabeler.AssignCIPLabels(copy)
    (bond,) = [b for b in copy.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
    oracle = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else None
    wire = {"seqCis": "z", "seqTrans": "e"}.get(desc, desc)
    if rdkit_disagrees:
        wire = {"E": "Z", "Z": "E"}[wire]
    assert oracle == wire, (desc, oracle)
    return desc, oracle, end.retained_occurrences


def published_controls():
    records = (
        (Path(__file__).resolve().parents[1] / "compounds.smi").read_text().splitlines()
    )
    for code, center, expected in (("VS202", 2, "R"), ("VS239", 1, "s")):
        (row,) = [r for r in records if f"\t{code}\t" in r]
        mol = Chem.MolFromSmiles(row.split("\t")[0])
        rdCIPLabeler.AssignCIPLabels(mol)
        assert mol.GetAtomWithIdx(center).GetProp("_CIPCode") == expected


def check(path, classpath):
    frames = StringIO()
    stock = {}
    published_controls()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            (
                "family",
                "left",
                "right",
                "cis",
                "redrawn",
                "rule",
                "sphere",
                "public",
                "RDKit",
                "retained",
                "SMILES",
            )
        )
        words = ["".join(letters) for letters in product("RS", repeat=4)]
        for left, right, cis in product(words, words, (True, False)):
            expected = prediction(left, right)
            mol = molecule(amino(left), amino(right), cis)
            for redraw in (False, True):
                order = list(range(mol.GetNumAtoms()))
                if redraw:
                    Random(415).shuffle(order)
                drawing = Chem.RenumberAtoms(mol, order)
                result = observe(drawing, order.index(3), expected, cis)
                writer.writerow(
                    (
                        "cyclobutane",
                        left,
                        right,
                        cis,
                        redraw,
                        *expected[:2],
                        *result,
                        Chem.MolToSmiles(drawing),
                    )
                )
        # The majority arm has 8R:4S (two RRS triplets at each of two N
        # atoms); the balanced arm has 6R:6S. The latter has the best
        # single homogeneous triplet if reference cardinality is skipped.
        for swapped, mirrored, cis in product((False, True), repeat=3):
            left, right = "RRSRRS", "RRRSSS"
            if mirrored:
                left, right = (
                    word.translate(str.maketrans("RS", "SR")) for word in (left, right)
                )
            if swapped:
                left, right = right, left
            mol = molecule(triplets(left), triplets(right), cis)
            result = observe(mol, 3, ("4b", 4, not swapped), cis, rdkit_disagrees=True)
            name = (
                f"majority-count-swap{int(swapped)}-mirror{int(mirrored)}-cis{int(cis)}"
            )
            writer.writerow(
                (name, left, right, cis, False, "4b", 4, *result, Chem.MolToSmiles(mol))
            )
            stock_row(frames, name, mol, (1, 3), result[1])
            stock[name] = result[1]
        # Among same-depth donors the brominated triplet ranks ahead of the
        # chlorinated one. Pooling both gives a false majority on the right.
        left, right = "RRRSSS", "RRSRRR"
        mol = molecule(triplets(left, True), triplets(right, True))
        result = observe(mol, 3, ("4b", 4, True), True)
        writer.writerow(
            (
                "higher-triplet",
                left,
                right,
                True,
                False,
                "4b",
                4,
                *result,
                Chem.MolToSmiles(mol),
            )
        )
        stock_row(frames, "higher-triplet", mol, (1, 3), result[1])
        stock["higher-triplet"] = result[1]

        left, right = "RRRR", "RRSR"
        mol = molecule(amino(left), amino(right), bridged=True)
        sites = [
            a.GetIdx()
            for a in mol.GetAtoms()
            if a.IsInRing() and a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
        ]
        assert len(sites) == 2
        for site in sites:
            assert list(occurrence_hands(mol, (1, 3), site)) == [{"R", "S"}] * 2
        for mode in ("suppressed", "full", "consensus"):
            result = observe(mol, 3, ("4b", 3, True), True, mode)
            writer.writerow(
                (
                    "bicyclic-" + mode,
                    left,
                    right,
                    True,
                    False,
                    "4b",
                    3,
                    *result,
                    Chem.MolToSmiles(mol),
                )
            )
        # Both 6:6 populations tie. Keeping each tripod together gives the
        # left homogeneous tripod priority, while pooling the twelve
        # equal-path donors ties. The public result records that boundary.
        left, right = "RRRSSS", "RRSRSS"
        mol = molecule(triplets(left), triplets(right))
        for mode in ("full", "suppressed", "consensus"):
            result = read(mol, core_copies=mode)
            end = next(e for e in result.ends if e.atom == 3)
            assert (result.descriptor, end.senior, end.rule) == (None, None, None)
        rdCIPLabeler.AssignCIPLabels(mol)
        oracle = mol.GetBondBetweenAtoms(1, 3).GetProp("_CIPCode")
        assert oracle == "Z"
        writer.writerow(
            (
                "parent-pooling-boundary",
                left,
                right,
                True,
                False,
                None,
                None,
                None,
                oracle,
                end.retained_occurrences,
                Chem.MolToSmiles(mol),
            )
        )
        stock_row(frames, "parent-pooling-boundary", mol, (1, 3), oracle)
        stock["parent-pooling-boundary"] = oracle
        left, right = "RRRR", "RRSR"
        # A single inversion breaks the identity of the two pendants at the
        # untagged ring carbon. Its missing tetrahedral frame is now material.
        bad = molecule(amino(left), amino(right))
        bad.GetAtomWithIdx(6).InvertChirality()
        assert read(bad).descriptor is None
        bad = molecule(amino(left), amino(right))
        bad.GetAtomWithIdx(6).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
        assert read(bad).descriptor is None
    path.with_suffix(".stock-input.tsv").write_text(frames.getvalue())
    if classpath:
        # The unchanged adapter checks every observed letter against its
        # individual fixed frame. Any mismatch or exception fails replay.
        subprocess.run(
            ["java", "-cp", classpath, "MixedRingOrderOracle"],
            input=frames.getvalue(),
            text=True,
            check=True,
        )
        path.with_suffix(".stock-observed.tsv").write_text(
            "id\tstock\n"
            + "".join(f"{name}\t{letter}\n" for name, letter in stock.items())
        )
    print(
        f"1024 two-twig frames, 8 reference-count disagreements, 4 additional readings and 1 ordering boundary checked with RDKit {rdBase.rdkitVersion}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument(
        "--classpath", help="Pinned stock Centres and compiled MixedRingOrderOracle"
    )
    args = parser.parse_args()
    check(args.output, args.classpath)
