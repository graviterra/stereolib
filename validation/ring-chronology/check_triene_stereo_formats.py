"""Replay indexed cyclododeca-1,5,9-triene stereo annotations using RDKit.

Run under Python with RDKit 2025.09.6. --export DIR writes record lists,
two multi-record SD files, and the decoded truth tables. Interpret each list as
alternatives for one observation. File membership does not assert a mixture.

Scope: local stereo annotations of this unchanged graph and native stereo
groups, with ordinary depictions for CTAB. No custom properties or coordinates
carrying the projection constraints. Atom maps transport site identity only.

RDKit group semantics (OR = one unknown substance, AND = mixture):
https://www.rdkit.org/docs/RDKit_Book.html#support-for-enhanced-stereochemistry
Bond collections STEBRELn/STEBRACn are documented by another implementation:
https://chython.readthedocs.io/latest/stereo.html
"""

import argparse
import csv
import io
from itertools import combinations, permutations, product
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler
from rdkit.Chem.EnumerateStereoisomers import EnumerateStereoisomers, StereoEnumerationOptions

from check_projected_alkene_network import DOUBLE_STARTS, triene_graph


WORDS = tuple(map("".join, product("EZ", repeat=3)))
ALTERNATIVES = ("ZZZ", "EEZ", "EZE", "ZEE")
FORMATS = {
    "SMILES": (Chem.MolToSmiles, Chem.MolFromSmiles, "alternatives.smi"),
    "CXSMILES": (Chem.MolToCXSmiles, Chem.MolFromSmiles, "alternatives.cxsmi"),
    "V2000": (Chem.MolToV2KMolBlock, Chem.MolFromMolBlock, "alternatives-v2000.sdf"),
    "V3000": (Chem.MolToV3KMolBlock, Chem.MolFromMolBlock, "alternatives-v3000.sdf"),
}


def annotated(word):
    mol = triene_graph()
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(atom.GetIdx() + 1)
    for i, letter in zip(DOUBLE_STARTS, word, strict=True):
        bond = mol.GetBondBetweenAtoms(i, i + 1)
        if letter == "?":
            bond.SetStereo(Chem.BondStereo.STEREOANY)
        else:
            bond.SetStereoAtoms(i - 1, i + 2)
            bond.SetStereo({"Z": Chem.BondStereo.STEREOCIS, "E": Chem.BondStereo.STEREOTRANS}[letter])
    Chem.SetDoubleBondNeighborDirections(mol)
    return mol


def indexed_word(record):
    """Recover the mapped cycle, erase maps and old labels, label its three C=C."""
    mol = Chem.Mol(record)
    atoms = {a.GetAtomMapNum(): a.GetIdx() for a in mol.GetAtoms()}
    assert set(atoms) == set(range(1, 13)) and mol.GetNumBonds() == 12
    assert mol.GetNumAtoms() == 12 and all(a.GetAtomicNum() == 6 for a in mol.GetAtoms())
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    for obj in (*mol.GetAtoms(), *mol.GetBonds()):
        for key in ("_CIPCode", "_CIPRank"):
            if obj.HasProp(key):
                obj.ClearProp(key)
    rdCIPLabeler.AssignCIPLabels(mol)
    letters = []
    for i in range(12):
        bond = mol.GetBondBetweenAtoms(atoms[i + 1], atoms[(i + 1) % 12 + 1])
        assert bond is not None
        if i in DOUBLE_STARTS:
            assert bond.GetBondType() == Chem.BondType.DOUBLE
            letters.append(bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "?")
        else:
            assert bond.GetBondType() == Chem.BondType.SINGLE
    return "".join(letters)


def support(mol):
    # Disable molecular-symmetry deduplication. EZE and EEZ are different
    # indexed answers even when the unlabelled structures are isomorphic.
    opts = StereoEnumerationOptions(unique=False, onlyUnassigned=True, tryEmbedding=False)
    return {indexed_word(isomer) for isomer in EnumerateStereoisomers(mol, opts)}


def expected_support(pattern):
    return {word for word in WORDS if all(p == "?" or p == w for p, w in zip(pattern, word))}


def check_local_annotations():
    rows = []
    for letters in product("EZ?", repeat=3):
        pattern = "".join(letters)
        mol = annotated(pattern)
        # Vary table order to require indexing by preserved atom identity.
        shuffled = Chem.RenumberAtoms(mol, [6, 2, 10, 3, 0, 8, 1, 9, 11, 7, 4, 5])
        for fmt, (write, read, _) in FORMATS.items():
            for source in (mol, shuffled):
                payload = write(source)
                parsed = read(payload)
                assert parsed is not None and not parsed.GetStereoGroups()
                assert indexed_word(parsed) == pattern, (fmt, pattern)
                got = support(parsed)
                assert got == expected_support(pattern), (fmt, pattern, got)
                assert got != set(ALTERNATIVES)
            rows.append([fmt, pattern, *(int(w in got) for w in WORDS)])
        # Chemaxon CX ring-bond fields name local configurations. The following
        # fixed traversal numbers the written bonds of interest 1, 5, 9.
        base = Chem.MolToSmiles(annotated("???"), canonical=False)
        fields = []
        for label, prefix in (("Z", "c"), ("E", "t"), ("?", "ctu")):
            indices = [str(i) for i, letter in zip(DOUBLE_STARTS, pattern) if letter == label]
            if indices:
                fields.append(prefix + ":" + ",".join(indices))
        raw_cx = base + " |" + ",".join(fields) + "|"
        parsed = Chem.MolFromSmiles(raw_cx)
        assert parsed is not None and indexed_word(parsed) == pattern
        assert support(parsed) == expected_support(pattern)
    return rows


def check_groups():
    rows = []
    source = annotated("EEZ")
    base = Chem.MolToSmiles(source, canonical=False)
    block = Chem.MolToV3KMolBlock(source)

    def check_dropped(case, payload, read, detail):
        mol = read(payload)
        assert mol is not None and not mol.GetStereoGroups(), case
        assert indexed_word(mol) == "EEZ" and support(mol) == {"EEZ"}, case
        rows.append([label, case, detail, 0, "EEZ"])

    for label, kind, cx, ct, bond_ct in (
        ("OR", Chem.StereoGroupType.STEREO_OR, "o1", "STEREL1", "STEBREL1"),
        ("AND", Chem.StereoGroupType.STEREO_AND, "&1", "STERAC1", "STEBRAC1"),
    ):
        # A positive tetrahedral control verifies that these group readers
        # and writers really are enabled. Compare memberships after reparse.
        control = Chem.MolFromSmiles(f"F[C@H](Cl)[C@H](Br)I |{cx}:1,3|")
        for fmt in ("CXSMILES", "V3000"):
            write, read, _ = FORMATS[fmt]
            parsed = read(write(control))
            groups = list(parsed.GetStereoGroups())
            assert len(groups) == 1 and groups[0].GetGroupType() == kind
            assert len(groups[0].GetAtoms()) == 2 and not groups[0].GetBonds()

        for members in ("1,5,9", "1,2,5,6,9,10"):
            suffix = f"{cx}:{members}"
            check_dropped("raw CXSMILES endpoints", f"{base} |{suffix}|", Chem.MolFromSmiles, suffix)
        for collection in (
            f"{ct} ATOMS=(6 2 3 6 7 10 11)",
            f"{bond_ct} BONDS=(3 2 6 10)",
        ):
            lines = f"M  V30 BEGIN COLLECTION\nM  V30 MDLV30/{collection}\nM  V30 END COLLECTION\n"
            payload = block.replace("M  V30 END CTAB", lines + "M  V30 END CTAB")
            check_dropped("raw V3000 collection", payload, Chem.MolFromMolBlock, collection)

        grouped = Chem.RWMol(source)
        ids = [grouped.GetBondBetweenAtoms(i, i + 1).GetIdx() for i in DOUBLE_STARTS]
        grouped.SetStereoGroups([Chem.CreateStereoGroup(kind, grouped, [], ids, 1)])
        assert [b.GetIdx() for b in grouped.GetStereoGroups()[0].GetBonds()] == ids
        for fmt, (write, read, _) in FORMATS.items():
            payload = write(grouped)
            detail = "group omitted"
            if fmt == "V3000":
                detail = f"MDLV30/{ct} ATOMS=(0)"
                assert detail in payload
            elif fmt == "V2000":
                assert "V2000" in payload
            elif fmt == "CXSMILES":
                assert f"{cx}:" not in payload
            check_dropped(f"bond-member API via {fmt}", payload, read, detail)
        auto = Chem.MolToMolBlock(grouped, forceV3000=False)
        assert "V3000" in auto and f"MDLV30/{ct} ATOMS=(0)" in auto
        check_dropped("default mol writer", auto, Chem.MolFromMolBlock, "promoted to V3000, empty atom list")
    return rows


def check_lists(export):
    rows = []
    for fmt, (write, read, filename) in FORMATS.items():
        records = [write(annotated(word)) for word in ALTERNATIVES]
        if fmt.startswith("V"):
            assert all(fmt in record.splitlines()[3] for record in records)
            payload = "".join(record + "$$$$\n" for record in records)
            parsed = list(Chem.ForwardSDMolSupplier(io.BytesIO(payload.encode())))
        else:
            payload = "\n".join(records) + "\n"
            parsed = [read(line) for line in payload.splitlines()]
        assert all(mol is not None and not mol.GetStereoGroups() for mol in parsed)
        observed = tuple(indexed_word(mol) for mol in parsed)
        assert observed == ALTERNATIVES
        check_registration_controls(observed)
        members = set.union(*(support(mol) for mol in parsed))
        assert members == set(ALTERNATIVES)
        rows.append([fmt, *(int(w in members) for w in WORDS)])
        if export:
            (export / filename).write_text(payload, encoding="utf-8")
    return rows


def check_registration_controls(words):
    """Test fixed site permutations and fixed local E/Z inversions after readback."""
    inverted = {"E": "Z", "Z": "E"}
    parity_preserving = []
    for order in permutations(range(3)):
        for flips in product((False, True), repeat=3):
            moved = tuple(
                "".join(inverted[word[i]] if flip else word[i]
                        for i, flip in zip(order, flips, strict=True))
                for word in words
            )
            if set(moved) == set(words):
                parity_preserving.append(moved)
    assert len(parity_preserving) == len(set(parity_preserving)) == 24
    for size, expected in enumerate((24, 6, 2, 1, 1)):
        for panel in combinations(range(len(words)), size):
            survivors = sum(all(moved[i] == words[i] for i in panel)
                            for moved in parity_preserving)
            assert survivors == expected, (panel, survivors)


def write_tsv(path, headings, rows):
    with path.open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(headings)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="DIR", help="write verified records and truth tables")
    export = parser.parse_args().export
    if export:
        export.mkdir(parents=True, exist_ok=True)
    local = check_local_annotations()
    groups = check_groups()
    unions = check_lists(export)
    if export:
        write_tsv(export / "local-records.tsv", ["format", "reading", *WORDS], local)
        write_tsv(export / "group-attempts.tsv", ["group", "case", "wire detail", "groups read", "word"], groups)
        write_tsv(export / "membership.tsv", ["format", *WORDS], unions)
    print(f"RDKit {rdBase.rdkitVersion}: 27 indexed local patterns × 4 formats × 2 atom orders;"
          " 27 raw CX ring-field controls")
    print(f"{len(groups)} C=C group attempts re-read as EEZ alone. Tetrahedral OR/AND controls passed.")
    print("In each format the four-record list admits ZZZ, EEZ, EZE, ZEE and excludes EEE, EZZ, ZEZ, ZZE.")
    print("24 signed site permutations preserve the even set. Any three distinct "
          "registered even references identify the correct transport; any two leave two candidates.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This validation requires assertions. Run without -O.")
    main()
