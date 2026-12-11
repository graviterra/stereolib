"""Replay fork inversions at a ring alkene with six pseudoasymmetric children.

Check all four fork-hand settings, both C=C faces, and their complete mirrors.
The probe reads the actual primary comparison on the Centres digraph and its
internal bond descriptor. LabelCip, RDKit and Jmol spell seqCis/seqTrans z/e.
The SDF supplies explicit H and coordinates without stereo annotations.
"""
import argparse
import csv
import os
import re
import subprocess
from collections import defaultdict
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import check, java, read_labels
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table, bond_table
from check_late_isotope_transfer import encode, labels
from check_three_child_class_census import constitution, drawing
from centres_rule4a_inheritance import classpaths
from refine_endocyclic_rule4a_coordinates import alkene_torsions, geometry_passes

HERE = Path(__file__).resolve().parent
INTERNAL = {"E": "E", "Z": "Z", "e": "seqTrans", "z": "seqCis"}


def panel():
    rows = {}
    for left, right, face, mirror in product((0, 1), repeat=4):
        name = f"111{left}_111{right}-f{face}-m{mirror}"
        hands = ("@" * (left + 1), "@" * (right + 1))
        marked = drawing((1, 1, 1), (1, 1, 1), fork_hands=hands)
        smi = re.sub(r":\d+(?=\])", "", marked)
        if face:
            check(smi.count("\\"), 1)
            smi = smi.replace("\\", "/")
        if mirror:
            smi = re.sub(r"@@?", lambda m: "@" if m[0] == "@@" else "@@", smi)
        if left == right:
            code = "Z" if left ^ face else "E"
            rule = "4b"
            prefix = [0] * 5 + [1 if left else -1]
        else:
            code = "e" if mirror ^ face else "z"
            rule = "5"
            prefix = [0] * 7 + [-2 if mirror else 2]
        rows[name] = (smi, face, code, rule, prefix)
    # Reflection and a face reversal are the same isomeric-SMILES class for
    # each mixed pair. On the diagonals this equivalence also swaps both hands.
    classes = defaultdict(set)
    for name, (smiles, *_) in rows.items():
        classes[Chem.MolToSmiles(Chem.MolFromSmiles(smiles))].add(name)
    expected = []
    for left, right, face in product((0, 1), repeat=3):
        mirror_left, mirror_right = (1-left, 1-right) if left == right else (left, right)
        expected.append(frozenset((f"111{left}_111{right}-f{face}-m0",
                                   f"111{mirror_left}_111{mirror_right}-f{1-face}-m1")))
    check(set(map(frozenset, classes.values())), set(expected))
    return rows


def trace(path, work, cp, queries):
    command = ["java", "-Xmx256m", "-cp", os.pathsep.join((str(work), cp)),
               "com.simolecule.centres.LateIsotopeTrace", str(path)]
    return subprocess.run(command, text=True, input="\n".join(queries) + "\n",
                          capture_output=True, check=True, timeout=90,
                          env={"PATH": os.environ["PATH"], "LANG": "C.UTF-8"}).stdout.splitlines()


def study(args):
    check(rdBase.rdkitVersion, "2025.09.6")
    cases = panel()
    smi_rows = [line.split() for line in args.smiles.read_text().splitlines()]
    check(smi_rows, [[row[0], name] for name, row in cases.items()])
    coords = blocks(args.sdf)
    check(set(coords), set(cases))
    jmol = read_jmol(args.sdf, args.jmol, args.sources)
    sites = constitution()
    near, far, left, right = (sites[tag] for tag in (51, 50, 41, 42))
    names = list(coords)
    queries, vectors, results = [], {}, {}
    for name, block in coords.items():
        smiles, face, code, rule, _ = cases[name]
        mol, _ = coordinate_mol(block)
        model = Chem.AddHs(Chem.MolFromSmiles(smiles))
        check(atom_table(mol), atom_table(model))
        check(bond_table(mol), bond_table(model))
        check(geometry_passes(mol, alkene_torsions(mol)), True)
        cosines, neighbors = carrier_cosines(mol, sites)
        check((cosines[0] * (-1)**face > .99, cosines[1] * (-1)**face < -.99), (True, True))
        rd = labels(mol)
        check(rd, labels(model))
        check((rd[near], rd[far]), (code, code))
        for i, (desc, _) in jmol[name].items():
            check(desc, rd.get(i, "-"))
        check((jmol[name][near][1], jmol[name][far][1]), (rule, "1a"))
        queries.append(f"{near}:{left}:{right} {far}:{neighbors[6]}:{neighbors[1]}")
        vectors[name] = encode(rd)
        results[name] = [name, code, *jmol[name][near], jmol[name][far][1]]

    paths = [",".join(str(sites[t + side]) for t in (41, 31, 21, 61, 11)) for side in (0, 1)]
    with TemporaryDirectory() as d:
        work = Path(d)
        stock, candidate = classpaths(work, args.centres, args.sort_source)
        java("-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", stock,
             "-d", work, HERE / "LateIsotopeTrace.java", HERE / "UnmarkedForkRows.java")
        for cp in (stock, candidate):
            check(read_labels(cp, args.smiles, len(cases)), vectors)
            check(read_labels(cp, args.sdf, len(cases)), vectors)
            traced = trace(args.sdf, work, cp, queries)
            check(len(traced), 2 * len(names))
            live = java("-cp", os.pathsep.join((str(work), cp)),
                        "com.simolecule.centres.UnmarkedForkRows", args.sdf, near,
                        *paths, "--with-parents").splitlines()
            for i, (name, row) in enumerate(zip(names, live, strict=True)):
                _, _, code, _, prefix = cases[name]
                title, internal, a, _, _, b, _, _, *parents = row.split("\t")
                check((title, internal, a, b), (name, INTERNAL[code], "s,s,s", "s,s,s"))
                for offset, values in enumerate((prefix, [1])):
                    index, focus, lcar, rcar, label, signs = traced[2 * i + offset].split("\t")
                    query = queries[i].split()[offset]
                    check((int(index), ":".join((focus, lcar, rcar)), label),
                          (i, query, internal))
                    check(list(map(int, signs.split(","))), values)
                results[name].extend([internal, ",".join(map(str, prefix)), "1", ",".join(parents)])

    if args.table:
        columns = ("internal", "branched_prefix", "other_prefix", "carrier_fork_aux_L_R")
        with args.table.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(["model", "rdkit", "jmol", "branched_rule", "other_rule",
                             *(f"{p}_{c}" for p in ("stock", "candidate") for c in columns)])
            writer.writerows(results.values())
    print("16 records, eight canonical isomeric SMILES. Full SMILES and coordinate vectors agree in RDKit and both Centres readers.")
    print("All Jmol carbon assignments agree. Both primary Centres traces and Jmol identify "
          "4b/1a for eight same-hand models and 5/1a for eight opposite-hand models.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for flag in ("smiles", "sdf", "centres", "sort-source", "jmol", "sources"):
        cli.add_argument("--" + flag, type=Path, required=True)
    cli.add_argument("--table", type=Path)
    study(cli.parse_args())
