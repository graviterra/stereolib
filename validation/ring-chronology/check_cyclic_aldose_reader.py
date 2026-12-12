"""Read raw, reindexed and mapped SMILES of the molecular name controls."""

import argparse
import csv
import json
import sys
from pathlib import Path
from random import Random

from rdkit import Chem, rdBase

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from check_glucopyranose_tree_cip import MONOMER, network_molecule
from check_mixed_cyclic_hexopyranose_names import cycle_sizes
from name_cyclic_aldose import name_cyclic_aldose
from read_cyclic_polyol_name import read_name

EXPORT = ROOT / "docs/papers/data/cyclic-glucan-names"


def shuffled(smiles: str, rng: Random, mapped: bool = False) -> str:
    mol = Chem.MolFromSmiles(smiles)
    order = list(range(mol.GetNumAtoms()))
    rng.shuffle(order)
    mol = Chem.RenumberAtoms(mol, order)
    if mapped:
        for atom in mol.GetAtoms():
            atom.SetAtomMapNum(1 + atom.GetIdx())
    return Chem.MolToSmiles(mol, canonical=False)


def negative_inputs(positive: str) -> dict[str, str]:
    mol = Chem.MolFromSmiles(positive)
    carbons = [a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6]
    hydroxyl = next(
        a.GetIdx()
        for a in mol.GetAtoms()
        if a.GetAtomicNum() == 8 and a.GetDegree() == 1
    )
    chiral = next(
        a.GetIdx()
        for a in mol.GetAtoms()
        if a.GetChiralTag() != Chem.ChiralType.CHI_UNSPECIFIED
    )
    isotope = Chem.Mol(mol)
    isotope.GetAtomWithIdx(carbons[0]).SetIsotope(13)
    methyl = Chem.RWMol(mol)
    methyl.AddBond(hydroxyl, methyl.AddAtom(Chem.Atom(6)), Chem.BondType.SINGLE)
    charge = Chem.Mol(mol)
    charge.GetAtomWithIdx(hydroxyl).SetFormalCharge(-1)
    radical = Chem.Mol(mol)
    radical.GetAtomWithIdx(hydroxyl).SetNumRadicalElectrons(1)
    radical.GetAtomWithIdx(hydroxyl).SetNoImplicit(True)
    unknown = Chem.Mol(mol)
    unknown.GetAtomWithIdx(chiral).SetChiralTag(Chem.ChiralType.CHI_UNSPECIFIED)
    linear, _ = network_molecule(2, [(0, 1, 4)], (), ())
    branched, _ = network_molecule(3, [(0, 1, 4), (1, 0, 4), (2, 0, 6)], (), ())
    rings, ids = network_molecule(2, [(0, 1, 2), (1, 0, 2)], (), ())
    furanose = Chem.RWMol(rings)
    c4, c5, o4, o5 = (ids[0, j] for j in (2, 1, 10, 6))
    furanose.RemoveBond(c4, o4)
    furanose.RemoveBond(c5, o5)
    furanose.AddBond(c4, o5, Chem.BondType.SINGLE)
    furanose.AddBond(c5, o4, Chem.BondType.SINGLE)
    return {
        "one five-membered sugar ring": Chem.MolToSmiles(furanose),
        "isotope": Chem.MolToSmiles(isotope),
        "explicit deuterium": "[2H]"
        + Chem.MolToSmiles(mol, rootedAtAtom=hydroxyl, canonical=False),
        "methylated hydroxyl": Chem.MolToSmiles(methyl),
        "charged hydroxyl": Chem.MolToSmiles(charge),
        "radical oxygen": Chem.MolToSmiles(radical),
        "unspecified stereo": Chem.MolToSmiles(unknown),
        "disconnected": positive + "." + positive,
        "free anomeric end": Chem.MolToSmiles(linear),
        "pendant residue": Chem.MolToSmiles(branched),
        "monomer": MONOMER,
        "enhanced stereo": positive + " |o1:3|",
        "trailing name": positive + " example",
        "double bond": "C=O",
        "non-carbohydrate heteroatom": "N" + positive,
    }


def check_o6_dimer(record: dict[str, str]) -> None:
    name = record["name"]
    assert Chem.MolToSmiles(read_name(name)) == record["expected_smiles"]
    assert name_cyclic_aldose(record["expected_smiles"]) == name
    stereo, parent = name[1:].split(")-")
    first, rest = stereo.split(",", 1)
    assert first in ("1R", "1S") and parent.startswith("2,9,15,16-")
    invalid = {
        "peroxide": f"({stereo})-" + parent.replace("2,9,15,16-", "2,3,15,16-", 1),
        "stereodescriptor on oxygen": f"(2{first[-1]},{rest})-{parent}",
        "missing stereodescriptor": f"({rest})-{parent}",
        "duplicate stereodescriptor": f"({first},{stereo})-{parent}",
    }
    for label, altered in invalid.items():
        try:
            read_name(altered)
        except ValueError:
            continue
        raise AssertionError(f"Accepted malformed O6 dimer: {label}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mixed", type=Path, default=EXPORT / "mixed-linkages.tsv")
    parser.add_argument(
        "--cyclodextrins", type=Path, default=EXPORT / "pubchem-cyclodextrins.json"
    )
    args = parser.parse_args()
    rng = Random(81321)
    with args.mixed.open(encoding="utf-8", newline="") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    assert rows and {r["incoming_slots"] for r in rows} >= {"22", "333", "2346", "6666"}
    for row in rows:
        assert name_cyclic_aldose(row["expected_smiles"]) == row["name"]
        assert (
            name_cyclic_aldose(shuffled(row["opsin_smiles"], rng, mapped=True))
            == row["name"]
        )

    public = json.loads(args.cyclodextrins.read_text())["PropertyTable"]["Properties"]
    cycloalternan = (
        ROOT / "docs/papers/data/cyclic-glucan-names/pubchem-cycloalternan.json"
    )
    public += json.loads(cycloalternan.read_text())["PropertyTable"]["Properties"]
    assert {r["CID"] for r in public} == {444913, 444041, 5287407, 11686063}
    for record in public:
        name = name_cyclic_aldose(shuffled(record["SMILES"], rng))
        assert name.replace("^", "") == record["IUPACName"]

    check_o6_dimer(next(r for r in rows if r["incoming_slots"] == "66"))
    reciprocal = next(r for r in rows if r["incoming_slots"] == "22")
    mol = Chem.MolFromSmiles(reciprocal["expected_smiles"])
    assert cycle_sizes(mol)[6] == 3
    assert name_cyclic_aldose(Chem.MolToSmiles(Chem.AddHs(mol))) == reciprocal["name"]
    invalid = negative_inputs(reciprocal["expected_smiles"])
    for label, smiles in invalid.items():
        try:
            name_cyclic_aldose(smiles)
        except ValueError:
            continue
        raise AssertionError(f"Accepted unsupported input: {label}")
    print(
        f"RDKit {rdBase.rdkitVersion}: {len(rows)} named controls in two atom orders, "
        f"{len(public)} PubChem names, {len(invalid)} rejected SMILES and 4 rejected O6 dimer names."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
