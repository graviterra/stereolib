"""One remote C–C closure maps the open PubChem alcohol to IUPAC's cyclopropyl example."""

import argparse
import hashlib
import json
import subprocess
from pathlib import Path

from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/remote-cyclopropyl"
OPSIN = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"


def descriptors(mol):
    for atom in mol.GetAtoms():
        atom.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return {
        a.GetIdx(): a.GetProp("_CIPCode")
        for a in mol.GetAtoms()
        if a.HasProp("_CIPCode")
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path)
    args = parser.parse_args()
    names = (DATA / "alcohol-names.txt").read_text().splitlines()
    smiles = (DATA / "alcohol.smi").read_text().splitlines()
    assert len(names) == len(smiles) == 2
    if args.opsin_jar:
        assert hashlib.sha256(args.opsin_jar.read_bytes()).hexdigest() == OPSIN
        run = subprocess.run(
            ["java", "-Xmx128m", "-jar", str(args.opsin_jar), "-osmi"],
            input="\n".join(names) + "\n",
            text=True,
            capture_output=True,
            check=True,
        )
        assert run.stdout.splitlines() == smiles
    structures = []
    for i, cid in enumerate((6992899, 66796251)):
        (row,) = json.loads((DATA / f"alcohol-{i}.json").read_text())["PropertyTable"][
            "Properties"
        ]
        assert row["CID"] == cid and row["IUPACName"] == names[i]
        mol = Chem.MolFromSmiles(row["SMILES"])
        parsed = Chem.MolFromSmiles(smiles[i])
        assert Chem.MolToInchiKey(mol) == Chem.MolToInchiKey(parsed) == row["InChIKey"]
        assert Chem.MolToSmiles(mol) == Chem.MolToSmiles(parsed)
        structures.append(mol)
    numbered = Chem.RenumberAtoms(
        structures[0], list(reversed(range(structures[0].GetNumAtoms())))
    )
    chain = Chem.MolFromSmarts("[CH3]-[CH2]-[CH2]-[CH]([OH])-[CH]([CH3])-[CH3]")
    for opened in (structures[0], numbered):
        ((end, _, start, focus, *_),) = opened.GetSubstructMatches(chain)
        old_order = tuple(
            a.GetIdx() for a in opened.GetAtomWithIdx(focus).GetNeighbors()
        )
        tag = opened.GetAtomWithIdx(focus).GetChiralTag()
        assert descriptors(opened) == {focus: "S"}
        edited = Chem.RWMol(opened)
        edited.AddBond(start, end, Chem.BondType.SINGLE)
        closed = edited.GetMol()
        Chem.SanitizeMol(closed)
        assert closed.GetAtomWithIdx(focus).GetChiralTag() == tag
        assert (
            tuple(a.GetIdx() for a in closed.GetAtomWithIdx(focus).GetNeighbors())
            == old_order
        )
        assert not closed.GetAtomWithIdx(focus).IsInRing()
        assert descriptors(closed) == {focus: "R"}
        assert Chem.MolToSmiles(closed) == Chem.MolToSmiles(structures[1])
    print(
        "PubChem 6992899 (S) -> 66796251 (R) by one carbon bond, retaining the carbinol frame."
    )


if __name__ == "__main__":
    main()
