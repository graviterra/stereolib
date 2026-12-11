"""Rebuild and replay the isotope-free three-child alkene reversal on C74H120.

Both quaternary forks carry three CH children. Each child carries two donors of
one constitutional type. Opposite donor configurations give a pseudoasymmetric
child. Equal configurations give a nonstereogenic child. All readers receive
identical explicit-H, parity-free V2000 coordinates.
"""

import argparse
import csv
import os
import sys
from hashlib import sha256
from itertools import pairwise, product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import check, java
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table, bond_table
from check_late_isotope_transfer import (
    check_stock_comparisons,
    compare_carriers,
    drawing,
    encode,
    labels,
)
from check_unmarked_fork_census import check_retained
from check_unmarked_rule4a_rings import PARENT_HASH
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem, rdMolDescriptors
from refine_endocyclic_rule4a_coordinates import (
    add_restraints,
    alkene_torsions,
    coordinate_block,
    geometry_passes,
)

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from centres_rule4a_inheritance import classpaths, structure_input
from centres_rule4a_inheritance import labels as java_labels

TYPES = ((21, "C#C"), (11, "C3CC3"), (61, "CC"))
CASES = tuple(product((("011", "100"), ("100", "011"), ("110", "001")), (0, 1)))


def child(tag, tail, rank):
    def donor(hand):
        return f"[C{hand}H](C){tail}"

    return f"[C@H:{tag}]({donor('@')}){donor('@@' if rank == '1' else '@')}"


def model(orientation, left, right):
    def arm(side, row):
        a, b, c = [
            child(tag + side, tail, rank)
            for (tag, tail), rank in zip(TYPES, row, strict=True)
        ]
        return f"[C@:{31 + side}]({a})({b}){c}"

    direction = "/" if orientation else "\\"
    smiles = (
        f"C7/[CH:50]=[C:51]8{direction}[C@H:41]({arm(0, left)})CCCC"
        f"[C@H:43]7CCCC[C@@H:42]8{arm(1, right)}"
    )
    mol = Chem.MolFromSmiles(smiles)
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in mol.GetAtoms() if a.GetAtomMapNum()}
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    mol.SetProp("_Name", f"ring9-L{left}-R{right}-flip{orientation}")
    return mol, sites


def component(mol, start, blocked):
    """Indices of the fragment obtained by cutting the indicated attachment bonds."""
    seen = set(blocked)
    pending = [start]
    result = []
    while pending:
        i = pending.pop()
        if i not in seen:
            seen.add(i)
            result.append(i)
            pending.extend(a.GetIdx() for a in mol.GetAtomWithIdx(i).GetNeighbors())
    return sorted(result)


def embedded(smiles, seed):
    fragment = Chem.AddHs(Chem.MolFromSmiles(smiles))
    params = AllChem.ETKDGv3()
    params.randomSeed = seed
    params.useRandomCoords = True
    params.maxIterations = 40
    check(AllChem.EmbedMolecule(fragment, params), 0)
    AllChem.MMFFOptimizeMolecule(fragment, maxIters=400)
    return Chem.RemoveHs(fragment).GetConformer().GetPositions()


def basis(vector, angle):
    axis = vector / np.linalg.norm(vector)
    normal = np.cross(axis, np.eye(3)[np.abs(axis).argmin()])
    normal /= np.linalg.norm(normal)
    third = np.cross(axis, normal)
    return np.array(
        [
            axis,
            normal * np.cos(angle) + third * np.sin(angle),
            third * np.cos(angle) - normal * np.sin(angle),
        ]
    )


def place(fragment, anchor, target, neighbors):
    """Align the attachment bond and select a torsion that avoids nearby carbons."""
    local = (fragment[1:] - fragment[0]) @ basis(fragment[1] - fragment[0], 0).T

    def overlap(positions):
        distances = np.linalg.norm(positions[:, None] - neighbors, axis=2)
        return (np.maximum(3.7 - distances, 0) ** 2).sum()

    return min(
        (
            local @ basis(target - anchor, t) + anchor
            for t in np.linspace(0, 2 * np.pi, 72, endpoint=False)
        ),
        key=overlap,
    )


def graft(mol, sites, parent, old_sites, rows, seed):
    # Keep the published ring skeleton and the direction of each pendant bond.
    xyz = np.zeros((mol.GetNumAtoms(), 3))
    old_xyz = parent.GetConformer().GetPositions()
    core = component(mol, 0, [sites[31], sites[32]])
    template = component(parent, 0, [old_sites[31], old_sites[32]])
    check(len(core), len(template))
    xyz[core] = old_xyz[template]
    filled = set(core)
    for side, row in enumerate(rows):
        carrier, fork = (sites[tag + side] for tag in (41, 31))
        children = [sites[tag + side] for tag, _ in TYPES]
        # The small asymmetric reference sets the four carbon rays of the fork.
        hub = embedded("C[C@](F)(Cl)Br", seed + side)
        rays = hub[2:] - hub[1]
        hub[2:] = hub[1] + 1.54 * rays / np.linalg.norm(rays, axis=1)[:, None]
        xyz[[fork, *children]] = place(
            hub,
            xyz[carrier],
            old_xyz[old_sites[31 + side]],
            xyz[sorted(filled - {carrier})],
        )
        filled.update((fork, *children))
        for j, (atom, (_, tail), rank) in enumerate(
            zip(children, TYPES, row, strict=True)
        ):
            fragment = embedded("C" + child(2, tail, rank), seed + side * 4 + j)
            branch = component(mol, atom, [fork])
            check(branch, list(range(atom, atom + len(fragment) - 1)))
            xyz[branch] = place(
                fragment, xyz[fork], xyz[atom], xyz[sorted(filled - {fork, atom})]
            )
            filled.update(branch)
    check(len(filled), len(xyz))
    conf = Chem.Conformer(len(xyz))
    for i, pos in enumerate(xyz):
        conf.SetAtomPosition(i, pos)
    copy = Chem.Mol(mol)
    copy.AddConformer(conf)
    return Chem.AddHs(copy, addCoords=True)


def refined(mol):
    start = Chem.Conformer(mol.GetConformer())
    torsions = alkene_torsions(mol)
    properties = AllChem.MMFFGetMoleculeProperties(mol)
    for phase in range(4):
        properties.SetMMFFVdWTerm(phase != 0)
        field = AllChem.MMFFGetMoleculeForceField(mol, properties, nonBondedThresh=100)
        add_restraints(field, mol, start, torsions, soften_contacts=phase == 0)
        field.Minimize(maxIts=1800, forceTol=0.005, energyTol=0.0001)
        if phase and geometry_passes(mol, torsions):
            block = coordinate_block(mol, mol.GetConformer())
            recovered, _ = coordinate_mol(block)
            if geometry_passes(recovered, torsions) and labels(mol) == labels(
                recovered
            ):
                return block
    return None


def generate(parents, sdf):
    check(sha256(parents.read_bytes()).hexdigest(), PARENT_HASH)
    source = blocks(parents)
    results = []
    for (left, right), orientation in CASES:
        key = f"three-classes-ring9-flip{orientation}-swap0-C"
        parent, _ = coordinate_mol(source[key])
        parent = Chem.RemoveHs(parent)
        _, old_sites = drawing(9, bool(orientation), False, True)
        mol, sites = model(orientation, left, right)
        for seed in range(18, 25):
            block = refined(graft(mol, sites, parent, old_sites, (left, right), seed))
            if block:
                results.append(block + "$$$$\n")
                break
        else:
            raise ValueError(
                f"Could not preserve complete configuration of {mol.GetProp('_Name')}"
            )
    sdf.write_text("".join(results))


def read_occurrences(sdf, jar, sites, work):
    source = Path(__file__).with_name("UnmarkedForkRows.java")
    java(
        "-m",
        "jdk.compiler/com.sun.tools.javac.Main",
        "-proc:none",
        "-cp",
        jar,
        "-d",
        work,
        source,
    )
    paths = [
        ",".join(str(sites[tag + side]) for tag in (41, 31, 21, 11, 61))
        for side in (0, 1)
    ]
    log = java(
        "-cp",
        os.pathsep.join((str(work), str(jar))),
        "com.simolecule.centres.UnmarkedForkRows",
        sdf,
        sites[51],
        *paths,
    )
    result = {}
    for line in log.splitlines():
        key, descriptor, *orders = line.split("\t")
        check(len(orders), 6)
        check(key in result, False)
        result[key] = descriptor, (orders[:3], orders[3:])
    return result


def write_table(directory, filename, header, rows):
    with (directory / filename).open("w", newline="") as handle:
        writer = csv.writer(handle, delimiter="\t", lineterminator="\n")
        writer.writerow(header.split())
        writer.writerows(rows)


def measure(args):
    raw = blocks(args.sdf)
    settings = {}
    for rows, orientation in CASES:
        mol, sites = model(orientation, *rows)
        settings[mol.GetProp("_Name")] = (rows, orientation, Chem.AddHs(mol))
    check(set(settings), set(raw))
    independent = read_jmol(args.sdf, args.jmol, args.sources)
    focus, other, left, right = (sites[i] for i in (51, 50, 41, 42))
    focus_rows, aux_rows, atom_rows = [], [], []
    traces = {"stock": [], "candidate": []}
    args.output_dir.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory() as temp:
        work = Path(temp)
        stock, candidate = classpaths(work, args.centres, args.sort_source)
        records, titles = structure_input(args.sdf, work)
        observed = {
            reader: dict(java_labels(work, cp, records, titles))
            for reader, cp in (("stock", stock), ("candidate", candidate))
        }
        occurrences = read_occurrences(args.sdf.resolve(), Path(stock), sites, work)
        check(set(occurrences), set(settings))
        for name, block in raw.items():
            rows, orientation, reference = settings[name]
            mol, _ = coordinate_mol(block)
            check(atom_table(mol), atom_table(reference))
            check(bond_table(mol), bond_table(reference))
            check(rdMolDescriptors.CalcMolFormula(mol), "C74H120")
            axis = mol.GetBondBetweenAtoms(focus, other)
            rings = mol.GetRingInfo().BondRings()
            check(min(len(r) for r in rings if axis.GetIdx() in r), 9)
            check(geometry_passes(mol, alkene_torsions(mol)), True)
            cosines, far = carrier_cosines(mol, sites)
            check(cosines[0] > 0, orientation == 0)
            rd = labels(mol)
            check(rd, labels(reference))
            check(observed["stock"][name], encode(rd))
            jm = independent[name]
            check(
                set(jm), {a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6}
            )
            # Every selected pair has different numbers of active children.
            first, second = rows
            stock_sign = 1 if first.count("1") > second.count("1") else -1
            direct_sign = 1 if first > second else -1
            stock_letter, direct_letter = (
                "Z" if cosines[0 if sign > 0 else 1] > 0 else "E"
                for sign in (stock_sign, direct_sign)
            )
            candidate_labels = {**rd, focus: direct_letter, other: direct_letter}
            check(observed["candidate"][name], encode(candidate_labels))
            check((rd[focus], rd[other]), (stock_letter, stock_letter))
            check(
                (jm[focus], jm[other]), ((direct_letter, "4a"), (direct_letter, "1a"))
            )
            for i in sorted(jm):
                check(candidate_labels.get(i, "-"), jm[i][0])
                atom_rows.append(
                    (name, i, rd.get(i, "-"), candidate_labels.get(i, "-"), *jm[i])
                )
            retained_letter, row_data = occurrences[name]
            check(retained_letter, stock_letter)
            for side, (row, values) in enumerate(zip(rows, row_data, strict=True)):
                indices = tuple(sites[tag + side] for tag, _ in TYPES)
                for a, b in pairwise(indices):
                    early = compare_carriers(
                        mol, sites[31 + side], (a, b), zero_duplicate_mass=True
                    )
                    check((early.rule, early.sign, early.first.sphere), ("1a", 1, 4))
                check_retained(tuple(map(int, row)), indices, values)
                aux_rows.append((name, side, *indices, row, *values))
            for reader, sign, desc in (
                ("stock", stock_sign, stock_letter),
                ("candidate", direct_sign, direct_letter),
            ):
                traces[reader].append(
                    [
                        ((focus, left, right), desc, [0, 0, 0, 0, sign]),
                        ((other, far[6], far[1]), desc, [1]),
                    ]
                )
            focus_rows.append(
                (
                    name,
                    *rows,
                    orientation,
                    *(f"{v:.6f}" for v in cosines),
                    stock_sign,
                    direct_sign,
                    rd[focus],
                    stock_letter,
                    direct_letter,
                    jm[focus][0],
                )
            )
        for reader, cp in (("stock", stock), ("candidate", candidate)):
            check_stock_comparisons(
                args.sdf.resolve(),
                cp,
                traces[reader],
                args.output_dir / f"{reader}-prefixes.tsv",
            )
    write_table(
        args.output_dir,
        "endpoints.tsv",
        "model left_row right_row flip cos_left cos_right stock_sign candidate_sign RDKit Centres candidate Jmol",
        focus_rows,
    )
    write_table(
        args.output_dir,
        "occurrences.tsv",
        "model side ethynyl cyclopropyl ethyl class_row retained_aux shallow_order complete_order",
        aux_rows,
    )
    write_table(
        args.output_dir,
        "atoms.tsv",
        "model atom_zero_based RDKit_and_Centres candidate Jmol Jmol_rule",
        atom_rows,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ("sdf", "centres", "sort-source", "jmol", "sources", "output-dir"):
        cli.add_argument("--" + option, type=Path, required=True)
    cli.add_argument(
        "--starting-sdf",
        type=Path,
        help="reconstruct coordinates from the two published ring frames",
    )
    args = cli.parse_args()
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        cli.error("Use RDKit 2025.09.6 with assertions enabled")
    if args.starting_sdf:
        generate(args.starting_sdf, args.sdf)
    measure(args)
    print(
        "Verified six C74H120 models, both signed endpoints, twelve live three-child rows and all carbon labels."
    )
