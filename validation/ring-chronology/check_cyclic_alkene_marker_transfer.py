"""Check that moving a binary mark to hydrogen preserves E/Z of two cyclic arms."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdDepictor

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from isotope_priority_key import carrier_keys
from check_hanson_duplicate_history import JAR_SHA256, read_labels
from fresh_isotope_priority import compare_carriers


def check(sdf, jar):
    # One isotope makes the input alkene stereogenic while the drawing is made.
    # Keep this one drawing for every model, including marks on the other ring.
    template = Chem.AddHs(Chem.MolFromSmiles(r"F/C=C(\C1C[13CH2]CC1)C1CCCC1"))
    rdDepictor.Compute2DCoords(template)
    template.GetAtomWithIdx(5).SetIsotope(0)
    expected = {}
    with Chem.SDWriter(str(sdf)) as writer:
        for site, sign, letter in ((5, 1, "Z"), (10, -1, "E")):
            for element, sphere in (("C", 3), ("H", 4)):
                mol = Chem.Mol(template)
                carbon = mol.GetAtomWithIdx(site)
                if element == "C":
                    carbon.SetIsotope(13)
                else:
                    hydrogens = [a for a in carbon.GetNeighbors() if a.GetAtomicNum() == 1]
                    assert len(hydrogens) == 2
                    for atom in hydrogens:
                        atom.SetIsotope(2)
                order = compare_carriers(mol, 2, (3, 8), zero_duplicate_mass=True)
                assert (order.sign, order.rule, order.first.sphere) == (sign, "2", sphere)
                left, right = carrier_keys(mol, 2, (3, 8), policy="zero")
                assert (left > right) - (left < right) == sign
                rdCIPLabeler.AssignCIPLabels(mol)
                assert mol.GetBondBetweenAtoms(1, 2).GetProp("_CIPCode") == letter
                name = f"ring-site-{site}-{element}"
                mol.SetProp("_Name", name)
                writer.write(mol)
                expected[name] = letter

    recovered = {}
    for mol in Chem.SDMolSupplier(str(sdf), removeHs=False):
        rdCIPLabeler.AssignCIPLabels(mol)
        recovered[mol.GetProp("_Name")] = mol.GetBondBetweenAtoms(1, 2).GetProp("_CIPCode")
    assert recovered == expected
    if jar:
        if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
            raise ValueError("Expected the pinned Centres 1.0 release jar")
        assert read_labels(jar, sdf, len(expected)) == {
            name: f"2{letter} 3{letter}" for name, letter in expected.items()}


if __name__ == "__main__":
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit("Expected RDKit 2025.09.6 with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--structures", type=Path)
    cli.add_argument("--centres-jar", default=os.environ.get("CENTRES_JAR"))
    args = cli.parse_args()
    with TemporaryDirectory() as directory:
        check(args.structures or Path(directory) / "alkene.sdf", args.centres_jar)
    print("Cyclic alkene arms: Z/Z and E/E at fixed geometry; Rule 2 moves from sphere 3 to 4.")
