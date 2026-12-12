"""Validate the correction against registered rings, independent archived Jmol
readings, parent-sensitive ligand ordering, and budget exhaustion."""
import argparse
import csv
import json
import sys
from itertools import product
from pathlib import Path

from rdkit import Chem, rdBase

from random_ring_screen import molfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from fresh_alkene_assignment import assign, from_smiles


def single(smiles, **kwargs):
    source = from_smiles(smiles)
    fixed, (row,) = assign(source, **kwargs)
    assert fixed.GetBondWithIdx(row["bond"]).GetProp("_CIPCode") == row["descriptor"]
    return row


def controls():
    cis = r"CCCCCCC/C1=C(\CCCCCCC)CCCCCC1"
    r = single(cis)
    assert (r["stock"], r["descriptor"], r["first_history_sphere"]) == ("E", "Z", 8)
    assert [e["sphere"] for e in r["ends"]] == [8, 8]
    assert r["first_return_occurrences_per_end"] == 1
    limit = max(e["occurrences"] for e in r["ends"])
    exhausted = single(cis, max_occurrences=limit-1)
    assert exhausted["status"] == "stock_budget" and exhausted["descriptor"] == "E"
    assert single(cis, max_occurrences=limit)["descriptor"] == "Z"
    for text, expected, sphere in [
        ("C/C=C(/C=O)C(O)O", 3, 3),
        ("C/C=C(/C(C(Cl)CC)C(F)C)C(C(Cl)C)C(F)CC", 3, 4),
        ("C/C=C(/c1ccncc1)c1ccccc1", 3, 4),
    ]:
        row = single(text)
        assert row["status"] == "certified_1a" and row["first_history_sphere"] is None
        assert (row["ends"][1]["senior"], row["ends"][1]["sphere"]) == (expected, sphere)
    # Opposite slashes on an incoming and an outgoing bond at the same
    # carbon put both carriers on the same side, which is inconsistent.
    valid = "F/C(/Cl)=C(/Br)I"
    assert single(valid)["descriptor"] == "E"
    malformed = from_smiles(valid)
    malformed.GetBondBetweenAtoms(1, 2).SetBondDir(Chem.BondDir.ENDDOWNRIGHT)
    for check in (lambda: from_smiles(r"F/C(\Cl)=C(/Br)I"), lambda: assign(malformed)):
        try:
            check()
        except ValueError as exc:
            assert "conflicting carrier directions" in str(exc)
        else:
            raise AssertionError("conflicting alkene carrier directions were accepted")
    # Atom labelling and any caller-supplied properties remain on the input.
    mol = from_smiles(r"C[C@](F)(Cl)C/C=C/C")
    mol.GetAtomWithIdx(1).SetProp("_CIPCode", "stale")
    out, rows = assign(mol)
    assert mol.GetAtomWithIdx(1).GetProp("_CIPCode") == "stale"
    assert out.GetAtomWithIdx(1).GetProp("_CIPCode") in ("R", "S")
    _, repeat = assign(out)
    assert [(r["stock"], r["descriptor"]) for r in rows] == [
        (r["stock"], r["descriptor"]) for r in repeat]
    print("Parent-block sorting, carbonyl back-duplicate, aromatic ligand, exact budget and copy controls passed.")


def archived(directory):
    expected = {r["case"]: r for r in csv.DictReader(
        (directory / "readers.tsv").read_text().splitlines(), delimiter="\t")}
    cases = [json.loads(line) for line in (directory / "cases.jsonl").read_text().splitlines()]
    assert len(cases) == len(expected) == 56
    assert {case["name"] for case in cases} == expected.keys()
    changed = 0
    for case in cases:
        for reverse in (False, True):
            bonds = [[j, i, n] if reverse and n == 2 else [i, j, n] for i, j, n in case["bonds"]]
            for mirror in (False, True):
                m = Chem.MolFromMolBlock(molfile(dict(case, bonds=bonds), mirror), removeHs=False)
                Chem.AssignStereochemistryFrom3D(m, replaceExistingTags=True)
                _, (row,) = assign(m)
                key = "jmol" + ("-reverse" if reverse else "") + ("-mirror" if mirror else "")
                assert row["descriptor"] == expected[case["name"]][key], (case["name"], row, key)
                assert row["status"] == "certified_1a"
                changed += row["descriptor"] != row["stock"]
    print(f"All 224 coordinate/ordering views match their archived Jmol readings; {changed} stock letters changed.")


def programmed(directory):
    sequences = {"".join(bits): "".join(bits) for bits in product("SB", repeat=3)}
    sequences["64-sites-all-cis"] = "B" * 64
    files = sorted((directory / "methyl-series").glob("*.smi"))
    assert {file.stem for file in files} == sequences.keys()
    for file in files:
        sequence = sequences[file.stem]
        _, rows = assign(from_smiles(file.read_text().strip()))
        assert len(rows) == len(sequence) and all(r["status"] == "certified_1a" for r in rows)
        assert [r["stock"] for r in rows] == ["E" if a == "B" else "Z" for a in sequence]
        assert {r["descriptor"] for r in rows} == {"Z"}
        for r, a in zip(rows, sequence, strict=True):
            assert r["first_history_sphere"] == 9
            assert {e["sphere"] for e in r["ends"]} == {9 if a == "B" else 5}
    print("Eight methyl trienes and the 64-site all-cis record recovered every symmetry-forced Z.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable validation assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saved-rings", type=Path, default=Path(__file__).parent/"random-rings/endocyclic-closure")
    parser.add_argument("--methyl-panel", type=Path, default=ROOT/"docs/papers/data/programmed-ring-returns")
    args = parser.parse_args()
    print(f"RDKit {rdBase.rdkitVersion}")
    controls()
    archived(args.saved_rings)
    programmed(args.methyl_panel)
