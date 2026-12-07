"""Reproduce the directional-SMILES collision on the reported hydrocarbon."""
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler


def read_marks(text):
    params = Chem.SmilesParserParams()
    params.sanitize = False
    params.removeHs = False
    mol = Chem.MolFromSmiles(text, params)
    Chem.SanitizeMol(mol)
    Chem.SetBondStereoFromDirections(mol)
    return mol


def axis(mol):
    return next(b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)


def main():
    print("RDKit", rdBase.rdkitVersion)
    original = Chem.GetUseLegacyStereoPerception()
    try:
        for mode in (True, False):
            Chem.SetUseLegacyStereoPerception(mode)
            for mark, name, retained, isotope_cip in [
                ("/", "13t", "BDIRZWDZIFMTFR-QURGRASLSA-N", "E"),
                ("\\", "13c", "BDIRZWDZIFMTFR-DQRAZIAOSA-N", "Z"),
            ]:
                text = "C1CCCCCCCCC/C2=C" + mark + "1CCCCCCCCCC2"
                normal = Chem.MolFromSmiles(text)
                directed = read_marks(text)
                assert Chem.MolToInchiKey(normal) == "BDIRZWDZIFMTFR-UHFFFAOYSA-N"
                assert axis(normal).GetStereo() == Chem.BondStereo.STEREONONE
                assert Chem.MolToInchiKey(directed) == retained
                restored = Chem.MolFromInchi(Chem.MolToInchi(directed))
                assert axis(restored).GetStereo() == Chem.BondStereo.STEREONONE
                isotope = Chem.MolFromSmiles("[13CH2]" + text[1:])
                rdCIPLabeler.AssignCIPLabels(isotope)
                assert axis(isotope).GetProp("_CIPCode") == isotope_cip
                print(name, "legacy", mode, "ordinary", Chem.MolToInchiKey(normal),
                      "preserved", retained, "isotope", isotope_cip)
    finally:
        Chem.SetUseLegacyStereoPerception(original)


if __name__ == "__main__":
    main()
