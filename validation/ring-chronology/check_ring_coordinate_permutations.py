"""Blind atom order and mirror challenge on the same supplied coordinate records."""

import argparse
import csv
import random
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

from check_hanson_duplicate_history import JAR_SHA256, check, read_labels
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table
from check_late_isotope_transfer import encode, labels
from rdkit import rdBase


def transformed(block, permutation, mirror):
    lines = block.splitlines()
    n = int(lines[3][:3])
    b = int(lines[3][3:6])
    lookup = {v: i for i, v in enumerate(permutation)}
    atoms = [lines[4 + i] for i in permutation]
    if mirror:
        atoms = [f"{-float(a[:10]):10.4f}" + a[10:] for a in atoms]
    bonds = []
    for line in reversed(lines[4 + n : 4 + n + b]):
        u, v = int(line[:3]) - 1, int(line[3:6]) - 1
        bonds.append(f"{lookup[u] + 1:3}{lookup[v] + 1:3}" + line[6:])
    extra = []
    for line in lines[4 + n + b : lines.index("M  END")]:
        parts = line.split()
        check(parts[:2], ["M", "ISO"])
        count = int(parts[2])
        rows = [
            (lookup[int(parts[3 + 2 * j]) - 1] + 1, int(parts[4 + 2 * j]))
            for j in range(count)
        ]
        extra.append(
            "M  ISO" + f"{count:3}" + "".join(f"{i:4}{rank:4}" for i, rank in rows)
        )
    return "\n".join([*lines[:4], *atoms, *bonds, *extra, "M  END"]) + "\n"


def transport(original, permutation, mirrored):
    mirror_table = str.maketrans("RS", "SR")
    return {
        i: original[old].translate(mirror_table) if mirrored else original[old]
        for i, old in enumerate(permutation)
        if old in original
    }


def replay(sdf, centres, jmol, sources, out):
    check(rdBase.rdkitVersion, "2025.09.6")
    check(sha256(centres.read_bytes()).hexdigest(), JAR_SHA256)
    raw = blocks(sdf)
    check(len(raw), 24)
    native = read_jmol(sdf, jmol, sources)
    rows = []
    with TemporaryDirectory() as tmp:
        for case, mirror in [("permuted", False), ("reflected", True)]:
            modified = Path(tmp) / "case.sdf"
            expected_stock = {}
            expected_jmol = {}
            with modified.open("w") as f:
                for name, block in raw.items():
                    mol, _ = coordinate_mol(block)
                    num = mol.GetNumAtoms()
                    perm = list(range(num))
                    random.Random(7291).shuffle(perm)
                    new = transformed(block, perm, mirror)
                    f.write(new + "$$$$\n")
                    rebuilt, _ = coordinate_mol(new)
                    original_atoms = atom_table(mol)
                    check(atom_table(rebuilt), [original_atoms[i] for i in perm])

                    rd = transport(labels(mol), perm, mirror)
                    check(labels(rebuilt), rd)
                    expected_stock[name] = encode(rd)
                    expected_jmol[name] = transport(
                        {i: v[0] for i, v in native[name].items()}, perm, mirror
                    )
            check(read_labels(centres, modified, len(raw)), expected_stock)
            jm = read_jmol(modified, jmol, sources)
            for name, expected in expected_jmol.items():
                obs = {i: s for i, (s, rule) in jm[name].items()}
                delta = [(i, s, obs[i]) for i, s in expected.items() if s != obs[i]]
                check(delta, [])
                rows.append((case, name, len(obs), len(delta), str(delta)))
    check(len(rows), 48)
    check(sum(row[2] for row in rows), 3072)
    with out.open("w") as f:
        w = csv.writer(f, delimiter="\t", lineterminator="\n")
        w.writerow(("operation", "model", "carbons", "jmol_mismatches", "mismatches"))
        w.writerows(rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("sdf", "centres", "jmol", "sources", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    replay(args.sdf, args.centres, args.jmol, args.sources, args.output)
    print(
        "Verified full carbon label vectors under renumbering and reflection in 48 records."
    )
