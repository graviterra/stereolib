"""Replay explicit diamond lattice frames and one MMFF94 run per example.

Use --export NEW_DIRECTORY to save the two V3000 ensembles, frame SMILES
and full measurements. The serialized coordinates are rounded. Minimization
uses unrounded ideal structures and is a computational diagnostic only.
"""

import argparse
import json
import sys
from pathlib import Path

import igraph as ig
from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import diamond_geometry as lattice
from diamond_molecules import require, symmetry, witness


def examples():
    for widths, r, n in (("0123", 2, 11), ("0345", 5, 35), ("1234", 4, 42), ("2345", 6, 101)):
        points = sorted(lattice.box(tuple(map(int, widths)), r))
        require(len(points) == n, "box size")
        yield f"box-C{n}", points, 1, 0
    for word, order, reversing in (
        ("", 24, 12), ("1", 12, 6), ("12", 4, 2), ("121", 4, 2),
        ("123", 2, 0), ("Y", 6, 3), ("1231", 2, 1), ("1234", 2, 0), ("12312", 12, 6)
    ):
        points = sorted(lattice.cages(lattice.cell_path(word)))
        yield "cells-" + (word or "empty"), points, order, reversing
        if word == "123":
            # Swap the first two axes with the original carbon indexing.
            yield "cells-123-mirror", [(b, a, c, d) for a, b, c, d in points], 2, 0


def check_pair(records):
    first, other = (records[k] for k in ("cells-123", "cells-123-mirror"))
    require(first["adjacency"] == other["adjacency"], "mirror graph")
    require(first["frames"].translate(str.maketrans("01", "10")) == other["frames"],
            "mirror frames")
    require(first["smiles"] != other["smiles"], "missing SMILES hand change")
    require(abs(first["mmff94"]["hh_min"] - other["mmff94"]["hh_min"]) < 1e-4,
            "mirror relaxation disagreement")
    # Negative control: a single inversion breaks the moving junction pair.
    word = first["frames"]
    motions = list(lattice.motions(first["sites"]))
    i = next(i for i, c in enumerate(word) if c != "-" and any(m[i] != i for m, _ in motions))
    corrupt = word[:i] + str(1 - int(word[i])) + word[i+1:]
    try:
        symmetry(first["adjacency"], corrupt, motions)
    except ValueError as error:
        if str(error) != "inconsistent frame transport":
            raise
    else:
        raise AssertionError("accepted a single-site inversion")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="NEW_DIRECTORY")
    out = parser.parse_args().export
    if out and out.exists():
        parser.error("choose a new export directory")
    records, ideal, relaxed = {}, [], []
    print(f"RDKit {rdBase.rdkitVersion}, igraph {ig.__version__}")
    print("record             formula     maps +/-    H-H (A) ideal -> MMFF94   status")
    for name, points, order, reversing in examples():
        row, start, end = witness(name, points)
        group, profile = row["symmetry"], row["profile"]
        require((group["bliss_order"], group["reversing"]) == (order, reversing), name)
        pre, post = row["ideal"], row["mmff94"]
        formula = f"C{profile['C']}H{profile['H']}"
        maps = f"{group['preserving']}/{reversing}"
        print(f"{name:18} {formula:11} {maps:11} {pre['hh_min']:.6f} -> "
              f"{post['hh_min']:.6f}         {post['status']}")
        require(post["converged"] and post["energy"] <= pre["energy"], name + " MMFF94")
        records[name] = row
        ideal.append(start)
        relaxed.append(end)
    check_pair(records)
    junctions = sum(row["junctions"] for row in records.values())
    retained = sum(row["default_smiles_tags"] for row in records.values())
    print(f"SMILES indexed frames {junctions}, default parser retains {retained}")
    if out:
        data = {
            "rdkit": rdBase.rdkitVersion, "igraph": ig.__version__,
            "units": "angstrom and kcal/mol; exact squared distance numerators over 30000",
            "frames": "zero-based sorted carbon neighbours, H last, 0 positive, 1 negative, - absent",
            "hh_min": "hydrogen pairs on distinct carbons, including adjacent parents",
            "mmff94": "single unrounded ideal start, unconstrained, 2000 iterations maximum",
            "records": records,
        }
        out.mkdir(parents=True)
        (out / "molecules.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
        (out / "ideal.sdf").write_text("".join(ideal))
        (out / "mmff94.sdf").write_text("".join(relaxed))
        (out / "frames.smi").write_text("".join(f"{r['smiles']}\t{k}\n" for k, r in records.items()))


if __name__ == "__main__":
    main()
