"""Regenerate the frozen cumulene coordinates and reread both terminals with pinned Jmol."""
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem
from rdkit.Chem import AllChem

from random_ring_screen import molfile
from check_figure14_regeneration import LAUNCHER, pinned_jmol_inputs


PANELS = Path(__file__).parent / "random-rings/alkene-auxiliaries/cumulene-panels.jsonl"
SIMPLE = {"allene": ("ClC=C=CCl", 1, 3), "triene": ("CC=C=C=CC", 1, 4),
          "cyclic": ("C1=C=CCCCCCC1", 0, 2)}


def donor_graph(length, configuration):
    mol = Chem.RWMol()
    for _ in range(length + 10):
        mol.AddAtom(Chem.Atom(6))
    for atom in range(length):
        mol.AddBond(atom, atom + 1, Chem.BondType.DOUBLE)
    mol.AddBond(length, length + 1, Chem.BondType.SINGLE)
    for side, donor in enumerate([length + 2, length + 6]):
        for a, b in [(0, donor), (donor, donor + 1), (donor, donor + 2), (donor + 2, donor + 3)]:
            mol.AddBond(a, b, Chem.BondType.SINGLE)
        tag = (Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
        mol.GetAtomWithIdx(donor).SetChiralTag(tag[(configuration >> side) & 1])
    graph = mol.GetMol()
    Chem.SanitizeMol(graph)
    return graph


def ring_graph(length, configuration):
    mol = Chem.RWMol()
    for _ in range(length + 11):
        mol.AddAtom(Chem.Atom(6))
    for i in range(length):
        mol.AddBond(i, i + 1, Chem.BondType.DOUBLE)
    mol.AddBond(length, length + 1, Chem.BondType.SINGLE)
    ring = [0, *range(length + 2, length + 7), 0]
    for left, right in zip(ring, ring[1:]):
        mol.AddBond(left, right, Chem.BondType.SINGLE)
    for index, site in enumerate([ring[1], ring[2], ring[4], ring[5]]):
        mol.AddBond(site, length + 7 + index, Chem.BondType.SINGLE)
        tag = (Chem.ChiralType.CHI_TETRAHEDRAL_CW, Chem.ChiralType.CHI_TETRAHEDRAL_CCW)
        mol.GetAtomWithIdx(site).SetChiralTag(tag[(configuration >> index) & 1])
    graph = mol.GetMol()
    Chem.SanitizeMol(graph)
    return graph


def regenerate(row):
    name, seed = row["name"], row["seed"]
    if name in SIMPLE:
        smiles, left, right = SIMPLE[name]
        mol = Chem.MolFromSmiles(smiles)
    elif name.startswith("ring"):
        left = 0
        right = {"ringaxial": 2, "ringplanar": 3}[name]
        mol = ring_graph(right, seed - 93881)
    else:
        right = {"donoraxial": 2, "donorplanar": 3}[name]
        left = 0
        mol = donor_graph(right, seed - 92771)
    mol = Chem.AddHs(mol)
    params = AllChem.ETKDGv3()
    params.useRandomCoords = True
    params.randomSeed = seed
    if AllChem.EmbedMolecule(mol, params) != 0:
        raise ValueError(f"embedding failed on {name} {seed}")
    points = [[round(v * 10000) for v in p] for p in mol.GetConformer().GetPositions()]
    if points != row["points"]:
        raise ValueError(f"coordinate mismatch on {name} {seed}")
    bonds = [(b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble())) for b in mol.GetBonds()]
    return dict(name=name, atoms=[a.GetSymbol() for a in mol.GetAtoms()], bonds=bonds, points=points), left, right


def main():
    if rdkit.__version__ != "2025.09.6":
        raise ValueError("coordinate regeneration requires RDKit 2025.09.6")
    expected, commands = {}, []
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        jar, _ = pinned_jmol_inputs(directory)
        launcher = directory / LAUNCHER
        for line in PANELS.read_text().splitlines():
            row = json.loads(line)
            case, left, right = regenerate(row)
            for mirror, label in zip([False, True], row["labels"], strict=True):
                key = f"{row['name']}-{row['seed']}-{int(mirror)}"
                (directory / f"{key}.mol").write_text(molfile(case, mirror))
                commands.extend([f'load "{key}.mol"', "calculate chirality",
                                 f'print "AXIS {key} [" + {{atomno={left+1}}}.chirality + "," + '
                                 f'{{atomno={right+1}}}.chirality + "]"'])
                expected[key] = label
        script = directory / "read.spt"
        script.write_text("\n".join([*commands, 'print "CUMULENES_DONE"']))
        run = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                              str(launcher), "-nos", str(script)], cwd=directory,
                             capture_output=True, text=True, check=True, timeout=180)
        log = run.stdout + run.stderr
    observed = {}
    for key, first, second in re.findall(r"^AXIS ([\w-]+) \[([A-Za-z]?),([A-Za-z]?)\]$", log, re.M):
        if first != second or key in observed:
            raise ValueError(f"conflicting Jmol readings on {key}")
        observed[key] = first or "-"
    if len(expected) != 104 or expected != observed or "CUMULENES_DONE" not in log.splitlines():
        raise ValueError("frozen cumulene labels do not reproduce")
    print("52 regenerated coordinate tables, 104 original/mirror Jmol readings")


if __name__ == "__main__":
    main()
