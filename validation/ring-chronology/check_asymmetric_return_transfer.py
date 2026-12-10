"""Read the nine asymmetric census skeletons through saturated R/S reporters.

For a simple neutral hydrocarbon with one C=C (p=q) and otherwise single
bonds, compare the original exterior ligands from a fresh p root. Cut p=q,
attach F and Cl to p, and two methyls to q. An exterior simple path reaching
q for the first time at distance k used to see two terminal copies of p,
one for ring closure and one for bond order. It now sees two carbon methyls.
The first altered atomic numbers are their children at k+2. Returns to p
elsewhere are terminal as before, so its F and Cl are outside the comparison.
Consequently every Rule 1a prefix through d+1 agrees (d is shortest exterior
p-to-q distance). Ties in sibling order at that depth have identical visible
rows. Only a strict decision within this horizon transfers by this argument.
There is no transfer claim here for later sequence rules or deeper decisions.

In each census case d=2. Compute the first three spheres on the saturated
reporter and read the tagged p independently with RDKit's tetrahedral CIP.
Optionally check four full isotope/stereo names through OPSIN. Atom numbers
reproduce the original zero-based census, with the focus bond 0=1.
"""

import argparse
import csv
import subprocess
import sys
from pathlib import Path

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

# Single bonds, in the original census atom numbering and bond insertion order.
CASES = {
    40: "03 04 12 13 23 24",
    56: "04 05 12 14 23",
    68: "03 05 12 13 23 24",
    144: "03 04 12 14 23 25 34",
    147: "04 05 12 14 23 25 34",
    150: "04 05 13 14 23 25 34",
    172: "03 04 12 13 23 24 25 34",
    174: "03 05 12 13 23 24 25 34",
    220: "04 05 12 14 23 24 25 34 35",
}
SINGLE = Chem.BondType.SINGLE
CW = Chem.ChiralType.CHI_TETRAHEDRAL_CW
CCW = Chem.ChiralType.CHI_TETRAHEDRAL_CCW


def neighbors(mol, idx, excluded):
    return [a for a in mol.GetAtomWithIdx(idx).GetNeighbors() if a.GetIdx() != excluded]


def marked_case(edges):
    pairs = [tuple(map(int, pair)) for pair in edges.split()]
    rw = Chem.RWMol()
    for _ in range(max(max(pair) for pair in pairs) + 1):
        rw.AddAtom(Chem.Atom(6))
    rw.AddBond(0, 1, Chem.BondType.DOUBLE)
    for left, right in pairs:
        rw.AddBond(left, right, SINGLE)
    mol = rw.GetMol()
    Chem.SanitizeMol(mol)
    skeleton = Chem.MolToSmiles(mol)
    shared, = ({a.GetIdx() for a in neighbors(mol, 0, 1)}
               & {a.GetIdx() for a in neighbors(mol, 1, 0)})
    mol.GetAtomWithIdx(shared).SetIsotope(13)
    return Chem.AddHs(mol), skeleton, shared


def reporter(mol, focus, partner):
    rw = Chem.RWMol(mol)
    rw.RemoveBond(focus, partner)
    for parent, element in ((focus, 9), (focus, 17), (partner, 6), (partner, 6)):
        cap = rw.AddAtom(Chem.Atom(element))
        rw.AddBond(parent, cap, SINGLE)
    result = rw.GetMol()
    Chem.SanitizeMol(result)
    return Chem.AddHs(result)


def prefix(mol, focus, port):
    """Single-bond reporter through sphere III, preserving each parent's row."""
    rows = []
    for child in neighbors(mol, port, focus):
        grandchildren = neighbors(mol, child.GetIdx(), port)
        row = tuple(sorted((atom.GetAtomicNum() for atom in grandchildren), reverse=True))
        rows.append((child.GetAtomicNum(), row))
    rows.sort(reverse=True)
    return ((mol.GetAtomWithIdx(port).GetAtomicNum(),),
            tuple(element for element, _ in rows), tuple(row for _, row in rows))


def tagged(mol, focus, tag):
    copy = Chem.Mol(mol)
    atom = copy.GetAtomWithIdx(focus)
    atom.SetChiralTag(tag)
    rdCIPLabeler.AssignCIPLabels(copy, atomsToLabel=[focus])
    letter = atom.GetProp("_CIPCode") if atom.HasProp("_CIPCode") else None
    return letter, Chem.MolToSmiles(Chem.RemoveHs(copy))


def read_cases(writer):
    names = {}
    writer.writerow(("ordinal", "skeleton", "carbon_13", "focus", "port0", "port1",
                     "senior", "sphere", "CW", "CCW", "CW_reporter_SMILES"))
    for ordinal, edges in CASES.items():
        mol, skeleton, shared = marked_case(edges)
        for focus, partner in ((0, 1), (1, 0)):
            saturated = reporter(mol, focus, partner)
            port0, port1, fluorine, chlorine = neighbors(saturated, focus, -1)
            assert (fluorine.GetAtomicNum(), chlorine.GetAtomicNum()) == (9, 17)
            ports = (port0.GetIdx(), port1.GetIdx())
            keys = [prefix(saturated, focus, port) for port in ports]
            assert keys[0] != keys[1], (ordinal, focus, "outside transfer horizon")
            sphere = next(i for i, (a, b) in enumerate(zip(*keys), 1) if a != b)
            senior = ports[keys[1] > keys[0]]
            cw, smiles = tagged(saturated, focus, CW)
            ccw, mirror = tagged(saturated, focus, CCW)
            # CW gives R for an even priority permutation. With port0
            # senior, [3,4,2,1] is odd and CW gives S.
            assert (cw, ccw) == (("S", "R") if senior == ports[0] else ("R", "S"))
            assert senior == shared and smiles != mirror
            writer.writerow((ordinal, skeleton, shared, focus, *ports, senior,
                             sphere, cw, ccw, smiles))
            if ordinal == 56:
                loc, stem = ((2, "2-chloro-2-fluoro-4,4-dimethyl") if focus == 0 else
                             (4, "4-chloro-4-fluoro-2,2-dimethyl"))
                for code, structure in ((cw, smiles), (ccw, mirror)):
                    names[f"({loc}{code})-{stem}(3-13C)hexane"] = structure
    return names


def check_horizon():
    # 1-(2-methylpropyl)cycloprop-1-ene: d=2, original ring arm loses
    # in IV (both carbon copies are terminal). After opening, its two
    # CH2-CH(Me)2 arms coincide even as complete constitutional trees.
    mol = Chem.AddHs(Chem.MolFromSmiles("CC(C)CC1=CC1"))
    bond, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
    focus, partner = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
    result = reporter(mol, focus, partner)
    port0, port1, _, _ = neighbors(result, focus, -1)
    assert prefix(result, focus, port0.GetIdx()) == prefix(result, focus, port1.GetIdx())
    for tag in (CW, CCW):
        assert tagged(result, focus, tag)[0] is None


def check_names(opsin, names):
    run = subprocess.run(["java", "-jar", str(opsin), "-osmi"],
                         input="\n".join(names) + "\n", capture_output=True, text=True, check=True)
    # OPSIN CLI reports its stdin mode on stderr. Every line must yield
    # a stereo- and isotope-preserving graph equal to the expected reporter.
    for (name, expected), text in zip(names.items(), run.stdout.splitlines(), strict=True):
        parsed = Chem.MolFromSmiles(text)
        assert parsed is not None and Chem.MolToSmiles(parsed) == expected, (name, text)
        print(name, expected, sep="\t", file=sys.stderr)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin", type=Path, help="optional strict OPSIN CLI jar for the four acyclic names")
    args = parser.parse_args()
    check_horizon()
    names = read_cases(csv.writer(sys.stdout, delimiter="\t", lineterminator="\n"))
    if args.opsin:
        check_names(args.opsin, names)
    print(f"RDKit {rdBase.rdkitVersion}: 18 endpoints, both tetrahedral parities and the horizon tie passed.",
          file=sys.stderr)
