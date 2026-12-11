"""Realize every pair of two-child Rule 4a class rows on one unmarked ring graph.

Each child has two constitutionally identical side chains with two independently
configurable methines each. Equal local frames make the child nonstereogenic,
opposite frames at both methines make it pseudoasymmetric, and changing one
methine makes it an ordinary stereogenic centre.
"""

import argparse
import csv
import os
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import JAR_SHA256, check, java, read_labels
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table, bond_table
from check_late_isotope_transfer import (
    check_stock_comparisons,
    compare_carriers,
    drawing,
    encode,
    labels,
)
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem
from refine_endocyclic_rule4a_coordinates import (
    add_restraints,
    alkene_torsions,
    coordinate_block,
    geometry_passes,
)

SOURCE = "three-classes-ring9-flip0-swap0-C"
CLASS_FLAGS = ((False, False), (True, True), (False, True))
ROWS = list(product(range(3), repeat=2))


def neighbors(mol, atom, number):
    return [
        n.GetIdx()
        for n in mol.GetAtomWithIdx(atom).GetNeighbors()
        if n.GetAtomicNum() == number
    ]


def frame(mol, xyz, previous, atom):
    (methyl,) = (n for n in neighbors(mol, atom, 6) if len(neighbors(mol, n, 1)) == 3)
    (following,) = (n for n in neighbors(mol, atom, 6) if n not in (previous, methyl))
    (hydrogen,) = neighbors(mol, atom, 1)
    volume = np.linalg.det(xyz[[previous, methyl, following]] - xyz[hydrogen])
    if abs(volume) < 0.5:
        raise ValueError("Degenerate donor stereochemistry")
    return methyl, following, hydrogen, volume > 0


def invert_donor(mol, xyz, atom, methyl, hydrogen):
    # A proper half-turn exchanges the directions of the H and methyl bonds.
    # Rotate the whole methyl group to retain its C-H geometry.
    directions = xyz[[methyl, hydrogen]] - xyz[atom]
    directions /= np.linalg.norm(directions, axis=1)[:, None]
    axis = directions.sum(axis=0)
    axis /= np.linalg.norm(axis)
    move = [hydrogen, methyl, *neighbors(mol, methyl, 1)]
    matrix = 2 * np.outer(axis, axis) - np.eye(3)
    xyz[move] = (xyz[move] - xyz[atom]) @ matrix + xyz[atom]


def set_class(mol, xyz, parent, child, rank):
    first, second = (n for n in neighbors(mol, child, 6) if n != parent)
    prev_a = prev_b = child
    for opposite in CLASS_FLAGS[rank]:
        _, next_a, _, sign_a = frame(mol, xyz, prev_a, first)
        methyl, next_b, hydrogen, sign_b = frame(mol, xyz, prev_b, second)
        if (sign_a != sign_b) != opposite:
            invert_donor(mol, xyz, second, methyl, hydrogen)
        check(frame(mol, xyz, prev_b, second)[3] != sign_a, opposite)
        prev_a, first, prev_b, second = first, next_a, second, next_b


def class_rank(descriptor):
    if descriptor == "-":
        return 0
    if descriptor in ("s", "r"):
        return 1
    if descriptor in ("S", "R"):
        return 2
    raise ValueError(f"Unexpected auxiliary class {descriptor!r}")


def name(left, right):
    return f"ring9-L{left[0]}{left[1]}-R{right[0]}{right[1]}"


def generate(sdf, output):
    parent, _ = coordinate_mol(blocks(sdf)[SOURCE])
    _, sites = drawing(9, False, False, True)
    for atom in parent.GetAtoms():
        atom.SetIsotope(0)
    # Preserve the original plain V2000 atom/bond blocks and only rewrite XYZ.
    original = blocks(sdf)[SOURCE].splitlines()
    end = 4 + parent.GetNumAtoms()
    with output.open("w") as out:
        for left, right in product(ROWS, repeat=2):
            xyz = parent.GetConformer().GetPositions()
            for side, row in enumerate((left, right)):
                for tag, rank in zip((21, 11), row, strict=True):
                    set_class(parent, xyz, sites[31 + side], sites[tag + side], rank)
            atoms = [
                "".join(f"{v:10.4f}" for v in pos) + line[30:]
                for pos, line in zip(xyz, original[4:end], strict=True)
            ]
            record = [
                name(left, right),
                *original[1:4],
                *atoms,
                *original[end : end + parent.GetNumBonds()],
                "M  END",
                "$$$$",
            ]
            out.write("\n".join(record) + "\n")


def refine_record(block):
    original, _ = coordinate_mol(block)
    expected = labels(original)
    working = Chem.Mol(original)
    properties = AllChem.MMFFGetMoleculeProperties(working)
    torsions = alkene_torsions(working)
    for phase in range(5):
        properties.SetMMFFVdWTerm(phase != 0)
        field = AllChem.MMFFGetMoleculeForceField(
            working, properties, nonBondedThresh=100.0
        )
        add_restraints(
            field,
            working,
            original.GetConformer(),
            torsions,
            soften_contacts=phase == 0,
        )
        field.Minimize(maxIts=2500, forceTol=0.004, energyTol=0.00002)
        if phase and geometry_passes(working, torsions):
            result = coordinate_block(original, working.GetConformer())
            rebuilt, _ = coordinate_mol(result)
            if labels(rebuilt) == expected:
                return result + "$$$$\n"
    raise ValueError(
        f"Refinement changed geometry or assignments for {original.GetProp('_Name')}"
    )


def refine(source, output):
    with ProcessPoolExecutor(max_workers=3) as workers:
        results = workers.map(refine_record, blocks(source).values())
        output.write_text("".join(results))


def staged(row):
    return sorted(row, reverse=True), row


def compare(left, right):
    return (left > right) - (left < right)


def retained_rows(sdf, centres, sites, work):
    source = Path(__file__).with_name("UnmarkedForkRows.java")
    java(
        "-m",
        "jdk.compiler/com.sun.tools.javac.Main",
        "-proc:none",
        "-cp",
        centres,
        "-d",
        work,
        source,
    )
    paths = [
        ",".join(str(sites[t + side]) for t in (41, 31, 21, 11)) for side in (0, 1)
    ]
    log = java(
        "-cp",
        os.pathsep.join((str(work), str(centres.resolve()))),
        "com.simolecule.centres.UnmarkedForkRows",
        sdf.resolve(),
        str(sites[51]),
        *paths,
    )
    result = {}
    for line in log.splitlines():
        key, letter, *orders = line.split("\t")
        check(len(orders), 6)
        if key in result:
            raise ValueError(f"Duplicate retained observation for {key}")
        result[key] = letter, (orders[:3], orders[3:])
    return result


def check_retained(ranks, indices, observed):
    descriptors, shallow, complete = observed
    actual = tuple(
        0 if v == "Unknown" else class_rank(v) for v in descriptors.split(",")
    )
    check(actual, ranks)
    full_order = tuple(map(int, complete.split(",")))
    shallow_order = tuple(map(int, shallow.split(",")))
    check(full_order, indices)
    check(set(shallow_order), set(indices))
    check(
        [actual[indices.index(i)] for i in shallow_order], sorted(actual, reverse=True)
    )


def measure(sdf, centres, jmol, sources, output, prefixes, occurrences, labels_output):
    if not __debug__:
        raise ValueError("The comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    check(sha256(centres.read_bytes()).hexdigest(), JAR_SHA256)
    raw = blocks(sdf)
    settings = {name(x, y): (x, y) for x, y in product(ROWS, repeat=2)}
    check(set(raw), set(settings))
    stock = read_labels(centres.resolve(), sdf.resolve(), len(raw))
    model, sites = drawing(9, False, False, True)
    for side in (0, 1):
        early = compare_carriers(
            model,
            sites[31 + side],
            (sites[21 + side], sites[11 + side]),
            zero_duplicate_mass=True,
        )
        check((early.rule, early.sign, early.first.sphere), ("1a", 1, 5))
    positions = tuple(sites[i] for i in (21, 11, 22, 12))
    focus, other = sites[51], sites[50]
    traces = []
    with TemporaryDirectory() as temp:
        directory = Path(temp)
        independent = {}
        # Separate JVM launches bound the size of Jmol's script and output.
        for start in range(0, len(raw), 9):
            batch = directory / f"models-{start}.sdf"
            batch.write_text(
                "".join(raw[key] + "$$$$\n" for key in list(raw)[start : start + 9])
            )
            independent.update(read_jmol(batch, jmol, sources))
        retained = retained_rows(sdf, centres, sites, directory)
        check(set(retained), set(raw))
        focus_rows, auxiliary_rows, site_rows = [], [], []
        for key, block in raw.items():
            left, right = settings[key]
            mol, _ = coordinate_mol(block)
            check(atom_table(mol), atom_table(model))
            check(bond_table(mol), bond_table(model))
            check(geometry_passes(mol, alkene_torsions(mol)), True)
            cosines, _ = carrier_cosines(mol, sites)
            check(cosines[0] > 0, True)
            rd = labels(mol)
            check(stock[key], encode(rd))
            jm = independent[key]
            for p, rank in zip(positions, left + right, strict=True):
                check(class_rank(rd.get(p, "-")), rank)
                check(class_rank(jm[p][0]), rank)
            first, second = compare(left, right), compare(staged(left), staged(right))
            rd_letter, jm_letter = rd[focus], jm[focus][0]
            stock_letter, observed_rows = retained[key]
            check(stock_letter, rd_letter)
            for side, (ranks, observed) in enumerate(
                zip((left, right), observed_rows, strict=True)
            ):
                indices = (sites[21 + side], sites[11 + side])
                check_retained(ranks, indices, observed)
                auxiliary_rows.append((key, "LR"[side], *indices, *observed))
            for i, (desc, rule) in jm.items():
                if i not in (focus, other):
                    check(desc, rd.get(i, "-"))
                site_rows.append((key, i, rd.get(i, "-"), rd.get(i, "-"), desc, rule))
            if left == right:
                check(
                    (rd_letter, jm[focus], jm[other]), ("Z", ("Z", "4b"), ("Z", "1a"))
                )
                fork_prefix = [0, 0, 0, 0, 0, 1]
            else:
                check(rd_letter, "Z" if second > 0 else "E")
                check(jm[focus], ("Z" if first > 0 else "E", "4a"))
                check(jm[other], (jm_letter, "1a"))
                fork_prefix = [0, 0, 0, 0, second]
            check(rd[other], rd_letter)
            traces.append(
                [
                    ((focus, sites[41], sites[42]), rd_letter, fork_prefix),
                    ((other, 0, neighbors(mol, other, 1)[0]), rd_letter, [1]),
                ]
            )
            focus_rows.append(
                (
                    key,
                    *left,
                    *right,
                    first,
                    second,
                    rd_letter,
                    rd_letter,
                    jm_letter,
                    jm[focus][1],
                )
            )
        check_stock_comparisons(sdf.resolve(), centres.resolve(), traces, prefixes)
        check(len(site_rows), 81 * 72)
        for target, header, rows in (
            (
                output,
                (
                    "model",
                    "B_L",
                    "A_L",
                    "B_R",
                    "A_R",
                    "inherited_sign",
                    "staged_sign",
                    "RDKit",
                    "Centres",
                    "Jmol",
                    "Jmol_fork_rule",
                ),
                focus_rows,
            ),
            (
                occurrences,
                (
                    "model",
                    "side",
                    "B_zero_based",
                    "A_zero_based",
                    "retained_B_A",
                    "shallow_child_order",
                    "complete_child_order",
                ),
                auxiliary_rows,
            ),
            (
                labels_output,
                ("model", "atom_zero_based", "rdkit", "centres", "jmol", "jmol_rule"),
                site_rows,
            ),
        ):
            if target:
                with target.open("w", newline="") as out:
                    writer = csv.writer(out, delimiter="\t", lineterminator="\n")
                    writer.writerow(header)
                    writer.writerows(rows)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--starting-sdf", type=Path)
    cli.add_argument("--refine-from", type=Path)
    cli.add_argument("--sdf", type=Path, required=True)
    for arg in (
        "centres",
        "jmol",
        "sources",
        "output",
        "prefixes",
        "occurrences",
        "labels-output",
    ):
        cli.add_argument("--" + arg, type=Path)
    args = cli.parse_args()
    if args.starting_sdf:
        generate(args.starting_sdf, args.sdf)
    if args.refine_from:
        refine(args.refine_from, args.sdf)
    if args.output:
        if any(x is None for x in (args.centres, args.jmol, args.sources)):
            cli.error("The three reader artifacts are required with --output")
        measure(
            args.sdf,
            args.centres,
            args.jmol,
            args.sources,
            args.output,
            args.prefixes,
            args.occurrences,
            args.labels_output,
        )
