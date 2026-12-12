"""Measure metal-centred handedness of the deposited Lambda [Co(en)3]3+ cation.

Run with NumPy and RDKit. Fractional coordinates and unit-cell parameters are
from IUCr dj2023, CCDC 2070495. The asymmetric unit contains a complete cation.
Chelates are inferred from Cartesian geometry before any handedness is read.
"""

import json
import subprocess
import sys
from decimal import Decimal
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, permutations, product
from pathlib import Path

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem import rdMolDescriptors


FIXTURE = Path(__file__).with_name("tris-chelate-structure") / "dj2023-coordinates.cif"
DIGEST = "81d30d7e9b016af18cfb9ae813413d8a68b923cba17aaed83af02f8b83e7903b"


def value(token):
    return Decimal(token.split("(")[0])


def coordinates():
    data = FIXTURE.read_bytes()
    assert sha256(data).hexdigest() == DIGEST
    # The archived excerpt has one atom loop. Its metadata and columns are
    # checked here; this reader is specific to the archived orthorhombic cell.
    metadata, loop = data.decode().split("loop_")
    tags = dict(line.split(None, 1) for line in metadata.splitlines() if line.startswith("_"))
    assert all(value(tags["_cell_angle_" + x]) == 90 for x in ("alpha", "beta", "gamma"))
    assert tags["_refine_ls_abs_structure_Flack"] == "0.017(9)"
    lengths = [value(tags["_cell_length_" + x]) for x in "abc"]
    headers = [s.strip() for s in loop.splitlines() if s.strip().startswith("_")]
    assert headers[:5] == ["_atom_site_type_symbol", "_atom_site_label", "_atom_site_fract_x",
                           "_atom_site_fract_y", "_atom_site_fract_z"]
    elements, points = {}, {}
    for row in loop.splitlines():
        fields = row.split()
        if fields and fields[0] in ("Co", "C", "N"):
            name = fields[1]
            assert fields[headers.index("_atom_site_occupancy")] == "1" and name not in points
            elements[name] = fields[0]
            points[name] = [length * value(t) for length, t in zip(lengths, fields[2:5], strict=True)]
    assert sorted(elements.values()) == sorted(["Co"] + ["N"]*6 + ["C"]*6)
    metal, = (n for n, z in elements.items() if z == "Co")
    centered = {n: np.array([float(v - m) for v, m in zip(p, points[metal], strict=True)])
                for n, p in points.items()}
    return elements, centered, metal, points


def infer_chelate_paths(elements, points, metal):
    mol = Chem.RWMol()
    indices = {name: mol.AddAtom(Chem.Atom(e)) for name, e in elements.items()}
    mol.GetAtomWithIdx(indices[metal]).SetFormalCharge(3)
    covalent = {n: set() for n in points if n != metal}
    donors = set()
    for a, b in combinations(points, 2):
        length = np.linalg.norm(points[a] - points[b])
        if metal in (a, b):
            other = b if a == metal else a
            if elements[other] == "N" and 1.85 < length < 2.10:
                mol.AddBond(indices[other], indices[metal], Chem.BondType.DATIVE)
                donors.add(other)
        elif 1.35 < length < 1.65 and "C" in (elements[a], elements[b]):
            covalent[a].add(b)
            covalent[b].add(a)
            mol.AddBond(indices[a], indices[b], Chem.BondType.SINGLE)
    paths = []
    for n in sorted(donors):
        c1, = covalent[n]
        c2, = covalent[c1] - {n}
        end, = covalent[c2] - {c1}
        assert elements[c1] == elements[c2] == "C" and end in donors and covalent[end] == {c2}
        if n < end:
            paths.append((n, c1, c2, end))
    assert len(paths) == 3 and {n for path in paths for n in path} == set(covalent)
    Chem.SanitizeMol(mol)
    assert rdMolDescriptors.CalcMolFormula(mol) == "C6H24CoN6+3"
    return paths, mol, indices


def handedness(pairs):
    a, b = np.transpose(pairs, (1, 0, 2))
    u, d = a + b, a - b
    n = np.cross(u[1]-u[0], u[2]-u[0])
    h = np.dot(d @ n, np.sum(d * np.cross(n, u), axis=1))
    t = [(d[i] @ d[j]) * (np.cross(d[i], d[j]) @ (u[i]-u[j]))
         for i, j in combinations(range(3), 2)]
    return h, np.array(t)


def ring_scores(pairs, backbones):
    # Red Book IR-9.3.4.14. Each N–N line and its associated C–C line
    # are unoriented; twice the difference of midpoints avoids a half-factor.
    a, b = np.transpose(pairs, (1, 0, 2))
    c, e = np.transpose(backbones, (1, 0, 2))
    d, f = a - b, c - e
    return np.sum(d*f, axis=1) * np.sum(np.cross(d, f) * (a+b-c-e), axis=1)


def cli_check(exact, metal, paths, sign, h, t, rings):
    def xyz(name):
        x, y, z = exact[name]
        coordinate = [sign*x, y, z]
        numbers = [float(v) for v in coordinate]
        # JSON decimal spelling reproduces each exact Cartesian cell product.
        assert [Decimal(str(v)) for v in numbers] == coordinate
        return numbers

    data = {"metal": xyz(metal), "chelates": [[xyz(p[0]), xyz(p[3])] for p in paths],
            "backbones": [[xyz(p[1]), xyz(p[2])] for p in paths]}
    tool = Path(__file__).resolve().parents[2] / "tools" / "tris_chelate_handedness.py"
    run = subprocess.run([sys.executable, str(tool)], input=json.dumps(data), text=True,
                         capture_output=True, check=True)
    reading = json.loads(run.stdout)
    assert np.isclose(float(Fraction(reading["H"])), sign*h, rtol=1e-12)
    assert np.allclose([float(Fraction(v)) for v in reading["skew_scores_12_13_23"]],
                       sign*t, rtol=1e-12)
    assert reading["unanimous_skew_line_reading"] == ("Lambda" if sign == 1 else "Delta")
    assert np.allclose([float(Fraction(v)) for v in reading["ring_skew_scores"]],
                       sign*rings, rtol=1e-12)
    assert reading["ring_readings"] == ["delta" if s > 0 else "lambda" for s in sign*rings]


def read_smiles(mol, points, indices, matrix):
    work = Chem.Mol(mol)
    conformer = Chem.Conformer(len(indices))
    conformer.Set3D(True)
    for n, i in indices.items():
        conformer.SetAtomPosition(i, matrix @ points[n])
    work.AddConformer(conformer)
    Chem.AssignStereochemistryFrom3D(work)
    metal, = [a for a in work.GetAtoms() if a.GetSymbol() == "Co"]
    assert metal.GetChiralTag() == Chem.ChiralType.CHI_OCTAHEDRAL
    text = Chem.MolToSmiles(work, isomericSmiles=True)
    again = Chem.MolFromSmiles(text)
    assert again is not None and Chem.MolToSmiles(again, isomericSmiles=True) == text
    assert rdMolDescriptors.CalcMolFormula(again) == "C6H24CoN6+3"
    return text


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    elements, points, metal, exact = coordinates()
    paths, mol, indices = infer_chelate_paths(elements, points, metal)
    assert paths == [("N1", "C1", "C2", "N2"), ("N3", "C3", "C4", "N4"), ("N5", "C5", "C6", "N6")]
    pairs = np.array([(points[path[0]], points[path[-1]]) for path in paths])
    backbones = np.array([(points[c1], points[c2]) for _, c1, c2, _ in paths])
    rings = ring_scores(pairs, backbones)
    assert np.allclose(rings, [16.79250438, -16.68424706, -16.79093539], rtol=0, atol=1e-7)
    h, t = handedness(pairs)
    assert np.isclose(h, -13730.367925, rtol=0, atol=1e-6)
    assert np.allclose(t, [-107.9222055, -107.9948949, -106.8518400], rtol=0, atol=1e-6)
    # Reordering ligands permutes the pair readouts. Either end may be chosen
    # first on each chelate. Both invariants also survive a proper rotation.
    rotation = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
    mirror = np.diag([-1, 1, 1])
    for matrix, sign in [(np.eye(3), 1), (rotation, 1), (mirror, -1)]:
        for order, swaps in product(permutations(range(3)), product((False, True), repeat=3)):
            changed = np.array([pairs[i][::-1] if swap else pairs[i] for i, swap in zip(order, swaps)])
            got_h, got_t = handedness(changed @ matrix.T)
            assert np.isclose(got_h, sign*h)
            assert np.allclose(np.sort(got_t), np.sort(sign*t))
            for flips in product((False, True), repeat=3):
                cs = np.array([backbones[i][::-1] if flip else backbones[i]
                               for i, flip in zip(order, flips)])
                assert np.allclose(ring_scores(changed @ matrix.T, cs @ matrix.T), sign*rings[list(order)])
    for sign in (1, -1):
        cli_check(exact, metal, paths, sign, h, t, rings)
    source = read_smiles(mol, points, indices, np.eye(3))
    assert read_smiles(mol, points, indices, rotation) == source
    reflected = read_smiles(mol, points, indices, mirror)
    assert "@OH21" in source and source.replace("@OH21", "@OH22") == reflected
    print(f"CCDC 2070495, published Lambda, 120 K; RDKit {rdBase.rdkitVersion}")
    print("Chelates:", "; ".join("-".join(p) for p in paths))
    print(f"H = {h:.8f} angstrom^7; T12, T13, T23 = {', '.join(f'{v:.8f}' for v in t)} angstrom^5")
    print("N–N/C–C scores:", ", ".join(f"{v:.8f}" for v in rings), "angstrom^5 (delta, lambda, lambda)")
    print(f"Deposited hand: {source}\nCartesian mirror: {reflected}")


if __name__ == "__main__":
    main()
