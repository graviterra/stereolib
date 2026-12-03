"""Regenerate the cyclic interaction fixtures and replay planar baselines with Centres 1.0."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import rdkit

from check_cumulene_interior import HERE, LABEL, regenerate, write_graph
from check_figure14_regeneration import pinned

TABLE = HERE / "random-rings/alkene-auxiliaries/interior-interactions.jsonl"
DIGEST = "5a9cb72ecc45ff37434c1be378a198e5bf613afd3bf986bc1aa857ba71af0493"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("centres_jar", type=Path)
    args = parser.parse_args()
    jar = pinned(args.centres_jar.resolve(), "99fd24cfbb73a138942cf30012980d2174b5a185c61739550a118b16ba1f03bd")
    if rdkit.__version__ != "2025.09.6" or hashlib.sha256(TABLE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("fixture or RDKit version mismatch")
    tables = [json.loads(line) for line in TABLE.read_text().splitlines()]
    expected = {}
    with TemporaryDirectory() as temp:
        root = Path(temp)
        inputs = []
        for row in tables:
            mol = regenerate(row)
            marked = [a.GetIdx() for a in mol.GetAtoms()
                      if a.GetAtomicNum() == 6 and a.GetDegree() == 2 and a.GetNoImplicit()
                      and a.GetFormalCharge() == 0 and a.GetNumRadicalElectrons() == 2]
            if marked != row["zeroH"]:
                raise ValueError(f"declared divalent sites disagree in {row['name']}")
            bonds = [b for b in mol.GetBonds() if b.GetBondTypeAsDouble() == 2]
            if len(bonds) % 2 == 0:
                continue  # The independent adapter reads ExtendedCisTrans.
            chain = [bonds[0].GetBeginAtomIdx(), *[b.GetEndAtomIdx() for b in bonds]]
            if any(b.GetBeginAtomIdx() != i for b, i in zip(bonds, chain[:-1], strict=True)):
                raise ValueError("expected consecutive double bonds in fixture order")
            for mirror in (False, True):
                label = row["base"]
                if mirror:
                    label = {"seqCis": "seqTrans", "seqTrans": "seqCis"}.get(label, label)
                points = [[-x if mirror else x, y, z] for x, y, z in row["points"]]
                path = root / f"{row['name']}-{int(mirror)}.graph"
                write_graph(mol, points, path, chain, (0, chain[-1] + 1))
                inputs.append(path.name)
                for direction in (0, 1):
                    expected[(path.name, direction)] = label
        run = subprocess.run(["java", "-Xmx256m", "-XX:-UsePerfData", "-cp", str(jar), str(HERE / "CumuleneInteriorCentres.java"),
                              *inputs], cwd=root, check=True, capture_output=True, text=True, timeout=150)
        if run.stderr.strip():
            raise ValueError(f"Centres emitted unexpected diagnostics: {run.stderr}")
        actual = {}
        for line in run.stdout.splitlines():
            name, direction, value = line.split()
            key = name, int(direction)
            if key in actual:
                raise ValueError(f"duplicate Centres reading: {key}")
            actual[key] = LABEL.get(value, value)
        if len(run.stdout.splitlines()) != len(expected) or actual != expected:
            raise ValueError(f"Centres readings {actual}, expected {expected}")
    print(f"{len(tables)} regenerated graphs and coordinate tables, {len(expected)} independent planar baseline readings")


if __name__ == "__main__":
    main()
