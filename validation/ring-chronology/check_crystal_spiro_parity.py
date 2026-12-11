"""Measure the spiro scaffold of Ly, Chen, Musaev and Davies' compound 37.

Pass their supporting information PDF, https://doi.org/10.1021/acscatal.6c00560.s002
(Figshare file 62401751, CC BY-NC 4.0). The coordinates and bonds come from
Tables S3, S5 and S8 of the X-ray report, CCDC 2492688. Requires pdftotext,
NumPy and RDKit. Only derived measurements are printed.
"""

import argparse
import re
import subprocess
import sys
from hashlib import sha256
from pathlib import Path

import numpy as np
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from spiro_chain_parity import SpiroFrames, coordinate_parity


PDF_HASH = "644f49ff30a61d87b01870a5f07cd038a8619ae1fa55048b04b1860dbeaf1df5"
FRAMES = {
    "C9": ("C10", "C12", "N1", "H9"),
    "C11": ("C10", "C12", "C13", "C15"),
    "C14": ("C13", "C15", "C16", "H14"),
}
# Kekulé representation of the two aromatic rings, four carbonyls and alkene
# in the authors' structure for 37. All other bonds in Table S5 are single.
DOUBLES = {frozenset(p.split("-")) for p in (
    "C2-C3", "C5-C6", "C7-C8", "C22-C23", "C24-C25", "C26-C27",
    "C1-O1", "C4-O2", "C17-O4", "C28-O6", "C20-C21",
)}
ATOM = r"(?:Cl|C|H|N|O)\d+[abc]?"
NUMBER = r"-?\d+(?:\.\d+)?\(\d+\)"


def table(text, heading, next_heading):
    return text.split(heading, 1)[1].split(next_heading, 1)[0]


def value(field):
    return float(field.split("(")[0])


def crystal(pdf):
    if sha256(pdf.read_bytes()).hexdigest() != PDF_HASH:
        raise ValueError("Expected the publisher's supporting information for compound 37")
    text = subprocess.run(["pdftotext", "-layout", pdf, "-"], capture_output=True,
                          check=True, text=True, timeout=30).stdout
    cell_report = table(text, "8. Xray Crystallography", "Structure Quality Indicators")
    lengths = [value(re.search(rf"\b{letter}/A\s+({NUMBER})", cell_report)[1]) for letter in "abc"]
    if "orthorhombic" not in cell_report or len(re.findall(r"/°\s+90\s*$", cell_report, re.MULTILINE)) != 3:
        raise ValueError("Expected the published orthorhombic right-handed Cartesian embedding")
    coords = (table(text, "Table S3: Fractional Atomic Coordinates", "Table S4:")
              + table(text, "Table S8: Hydrogen Fractional Atomic Coordinates", "Citations"))
    xyz = {}
    for row in re.finditer(rf"^({ATOM})\s+({NUMBER})\s+({NUMBER})\s+({NUMBER})\s+{NUMBER}\s*$",
                           coords, re.MULTILINE):
        xyz[row[1]] = np.array([value(x) for x in row.groups()[1:]]) * lengths / 10000
    if len(xyz) != 65:
        raise ValueError(f"Expected 65 labelled atoms, found {len(xyz)}")
    mol = Chem.RWMol()
    ids = {label: mol.AddAtom(Chem.Atom(re.match(r"[A-Z][a-z]?", label)[0])) for label in xyz}
    bonds = table(text, "Table S5: Bond Lengths", "Table S6: Bond Angles")
    for a, b, length in re.findall(rf"\b({ATOM})\s+({ATOM})\s+({NUMBER})", bonds):
        if abs(np.linalg.norm(xyz[a] - xyz[b]) - value(length)) > 0.012:
            raise ValueError(f"Coordinates disagree with the tabulated {a}–{b} bond")
        bond = Chem.BondType.DOUBLE if frozenset((a, b)) in DOUBLES else Chem.BondType.SINGLE
        mol.AddBond(ids[a], ids[b], bond)
    Chem.SanitizeMol(mol)
    if len(Chem.GetMolFrags(mol)) != 1 or mol.GetNumBonds() != 69:
        raise ValueError("Incomplete connectivity from Table S5")
    for pole, neighbours in FRAMES.items():
        actual = {a.GetIdx() for a in mol.GetAtomWithIdx(ids[pole]).GetNeighbors()}
        if actual != {ids[name] for name in neighbours}:
            raise ValueError(f"The frame does not match the four bonds at {pole}")
    return mol, ids, xyz


def measure(pdf):
    mol, ids, xyz = crystal(pdf)
    layout = SpiroFrames(False, (4, 4), {ids[p]: tuple(ids[n] for n in ns) for p, ns in FRAMES.items()})
    print("geometry\tC9_det_A3\tC11_det_A3\tC14_det_A3\tscaffold_sign\texterior_C16")
    for mirrored in (False, True):
        sample = Chem.Mol(mol)
        conf = Chem.Conformer(len(ids))
        scale = np.array([-1 if mirrored else 1, 1, 1])
        for label, i in ids.items():
            conf.SetAtomPosition(i, xyz[label] * scale)
        sample.AddConformer(conf)
        signed = []
        for ports in layout.poles.values():
            a, b, c, d = conf.GetPositions()[list(ports)]
            signed.append(np.linalg.det([a-d, b-d, c-d]))
        reference = np.array([-8.261579, -10.282512, 8.643735]) * scale[0]
        np.testing.assert_allclose(signed, reference, rtol=0, atol=0.000001)
        sign, minimum = coordinate_parity(sample, layout)
        Chem.AssignStereochemistryFrom3D(sample, replaceExistingTags=True)
        rdCIPLabeler.AssignCIPLabels(sample)
        exterior = sample.GetAtomWithIdx(ids["C16"]).GetProp("_CIPCode")
        if (sign, exterior) != ((-1, "R") if mirrored else (1, "S")):
            raise ValueError("Unexpected scaffold parity or exterior configuration")
        np.testing.assert_allclose(minimum, min(map(abs, signed)))
        print("mirror" if mirrored else "crystal", *(f"{v:.6f}" for v in signed),
              f"{sign:+d}", exterior, sep="\t")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("pdf", type=Path)
    measure(cli.parse_args().pdf)
