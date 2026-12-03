"""Regenerate the triene discriminators and compare Jmol and Centres on the same coordinates."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem
from rdkit.Chem import AllChem

from check_figure14_regeneration import LAUNCHER, pinned, pinned_jmol_inputs

HERE = Path(__file__).resolve().parent
TABLE = HERE / "random-rings/alkene-auxiliaries/interior-trienes.jsonl"
TABLE_SHA = "9d9455cce251308b99634a6b03526af6eca81e4640b010248a3025dd3bd2a90b"
LABEL = {"z": "seqCis", "e": "seqTrans", "": "tie", "Z": "Z", "E": "E"}


def difference(a, b):
    return [x - y for x, y in zip(a, b, strict=True)]


def cross(a, b):
    return [a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0]]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def write_graph(m, points, path, chain=(1, 2, 3, 4), references=(0, 5)):
    lines = [f"A {a.GetAtomicNum()} {a.GetFormalCharge()}" for a in m.GetAtoms()]
    for b in m.GetBonds():
        lines.append(f"B {b.GetBeginAtomIdx()} {b.GetEndAtomIdx()} {int(b.GetBondTypeAsDouble())}")
    for a in m.GetAtoms():
        kids = [n.GetIdx() for n in a.GetNeighbors()]
        if len(kids) == 4:
            u, v, w = [difference(points[i], points[kids[3]]) for i in kids[:3]]
            volume = dot(u, cross(v, w))
            if volume == 0:
                raise ValueError(f"flat tetrahedron at {a.GetIdx()}")
            lines.append("T " + " ".join(map(str, [a.GetIdx(), *kids, 2 if volume < 0 else 1])))
    # Only relative geometry is supplied to Centres. Each reader ranks its own ligands.
    start, end = chain[0], chain[-1]
    first, last = references
    axis = difference(points[end], points[start])
    near = cross(axis, difference(points[first], points[start]))
    far = cross(axis, difference(points[last], points[end]))
    side = dot(near, far)
    if side == 0:
        raise ValueError("ambiguous terminal geometry")
    middle = len(chain) // 2
    carrier = m.GetBondBetweenAtoms(chain[middle-1], chain[middle]).GetIdx()
    lines.append(f"X {start} {end} {first} {last} {carrier} {2 if side > 0 else 1}")
    path.write_text("\n".join(lines))


def regenerate(row):
    mol = Chem.AddHs(Chem.MolFromSmiles(row["smiles"]))
    p = AllChem.ETKDGv3()
    p.randomSeed, p.useRandomCoords = row["seed"], True
    if AllChem.EmbedMolecule(mol, p) != 0:
        raise ValueError("failed embedding")
    observed = ([a.GetSymbol() for a in mol.GetAtoms()], [a.GetFormalCharge() for a in mol.GetAtoms()],
                [[b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble())] for b in mol.GetBonds()],
                [[round(x*10000) for x in pt] for pt in mol.GetConformer().GetPositions()])
    if observed != tuple(row[k] for k in ("atoms", "charges", "bonds", "points")):
        raise ValueError(f"failed regeneration on {row['smiles']}")
    return mol


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("centres_jar", type=Path)
    args = parser.parse_args()
    if rdkit.__version__ != "2025.09.6":
        raise ValueError("RDKit 2025.09.6 required")
    centres = pinned(args.centres_jar.resolve(), "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd")
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        jmol, _ = pinned_jmol_inputs(directory)
        launcher = directory / LAUNCHER
        if hashlib.sha256(TABLE.read_bytes()).hexdigest() != TABLE_SHA:
            raise ValueError("interior-triene fixture digest changed")
        rows = [json.loads(line) for line in TABLE.read_text().splitlines()]
        if len(rows) != 8 or len({(row["name"], row["seed"]) for row in rows}) != 8:
            raise ValueError("expected eight unique source structures")
        expected_jmol, expected_centres, commands = {}, {}, []
        for row in rows:
            mol = regenerate(row)
            for mirror in range(2):
                key = f"{row['name']}-{row['seed']}-{mirror}"
                if key in expected_jmol:
                    raise ValueError(f"repeated {key}")
                pts = [[-x if mirror else x, y, z] for x, y, z in row["points"]]
                for i, pt in enumerate(pts):
                    mol.GetConformer().SetAtomPosition(i, [x/10000 for x in pt])
                (directory / f"{key}.mol").write_text(Chem.MolToMolBlock(mol))
                write_graph(mol, pts, directory / f"{key}.graph")
                commands += [f'load "{key}.mol"', "calculate chirality",
                             f'print "INTERIOR {key} [" + {{atomno=2}}.chirality + "," + {{atomno=5}}.chirality + "]"']
                expected_jmol[key] = row["jmol"][mirror]
                for direction in range(2):
                    expected_centres[(key, str(direction))] = row["centres"][mirror]
        (directory / "read.spt").write_text("\n".join(commands + ['print "INTERIOR_DONE"']))
        opts = dict(cwd=directory, check=True, capture_output=True, text=True, timeout=150)
        run = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jmol),
                              str(launcher), "-nos", "read.spt"], **opts)
        log = run.stdout + run.stderr
        readings = re.findall(r"^INTERIOR ([\w-]+) \[([zZeE]?),([zZeE]?)\]$", log, re.M)
        if (len(readings) != 16 or "INTERIOR_DONE" not in log.splitlines()
                or any(a != b for _, a, b in readings)
                or {k: LABEL[a] for k, a, b in readings} != expected_jmol):
            raise ValueError("Jmol replay mismatch")
        run = subprocess.run(["java", "-Xmx256m", "-cp", str(centres), str(HERE / "CumuleneInteriorCentres.java"),
                              *[f"{k}.graph" for k in expected_jmol]], **opts)
        # The upstream Labeller may catch assignment exceptions and emit them
        # on stderr while returning successfully, including an apparent tie.
        if run.stderr.strip():
            raise ValueError(f"Centres emitted unexpected diagnostics: {run.stderr}")
        parsed = re.findall(r"^([\w-]+)\.graph ([01]) (\w+)$", run.stdout, re.M)
        if len(parsed) != 32 or {(k, d): v for k, d, v in parsed} != expected_centres:
            raise ValueError("Centres replay mismatch")
    print("8 structures regenerated, 16 Jmol readings, 32 Centres readings in both endpoint orders")


if __name__ == "__main__":
    main()
