"""Replay the 64 binary three-child rows and a reciprocal C=C geometry.

The isotope-free C31H46Cl8F8 models carry explicit hydrogen and plain XYZ.
Each child methine carries two CH(F)Cl, CH(Me)Cl or CH(Me)F groups. Its bit
specifies identical or opposite donor configurations. Tables use zero-based
indices except for the optional complete label vectors, which are one-based.
"""

import argparse
import csv
from hashlib import sha256
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_acyclic_rule4a import jmol_read
from check_hanson_duplicate_history import check
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol
from check_late_isotope_jmol import JMOL, SOURCES, atom_table, bond_table
from check_late_isotope_transfer import check_stock_comparisons, compare_carriers, encode, labels
from check_unmarked_fork_census import class_rank
from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula
from rdkit.Chem.rdMolTransforms import GetDihedralDeg
from refine_endocyclic_rule4a_coordinates import alkene_torsions, geometry_passes

# check_late_isotope_transfer adds the repository tools directory to sys.path.
import centres_rule4a_inheritance as intervention

WORDS = tuple(f"{i:03b}" for i in range(8))
CASES = [*product(WORDS, WORDS, (True,)), ("011", "100", False)]
GROUPS = (("F", "Cl"), ("C", "Cl"), ("C", "F"))


def title(left, right, trans):
    return f"L{left}-R{right}-{int(trans)}"


def reference(left, right, trans):
    def arm(side, row):
        children = []
        for index, (bit, (x, y)) in enumerate(zip(row, GROUPS, strict=True)):
            second = "@@" if bit == "1" else "@"
            children.append(
                f"[C@H:{10 + 100*side + index}]([C@H]({x}){y})[C{second}H]({x}){y}"
            )
        a, b, c = children
        return f"[C@:{5 + 100*side}]({a})({b}){c}"

    slash = "/" if trans else "\\"
    mol = Chem.MolFromSmiles(f"C/[CH:1]=[C:2]({slash}{arm(0,left)}){arm(1,right)}")
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in mol.GetAtoms() if a.GetAtomMapNum()}
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    return Chem.AddHs(mol), sites


def sign(left, right):
    return (left > right) - (left < right)


def letter(order, trans):
    if not order:
        return "-"
    return "E" if (order > 0) == trans else "Z"


def check_child_order(model, sites):
    for side in (0, 100):
        root = sites[5 + side]
        for i, j in combinations(range(3), 2):
            pair = (sites[10 + side + i], sites[10 + side + j])
            obs = compare_carriers(model, root, pair)
            check((obs.rule, obs.sign, obs.first.sphere), ("1a", 1, 3))


def measure(args):
    if not __debug__:
        raise ValueError("The stock comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    for jar, digest in ((args.jmol, JMOL), (args.sources, SOURCES)):
        check(sha256(jar.read_bytes()).hexdigest(), digest)
    raw = blocks(args.sdf)
    check(set(raw), {title(*case) for case in CASES})
    model, sites = reference("011", "100", True)
    check_child_order(model, sites)
    rows = []
    with TemporaryDirectory() as directory:
        work = Path(directory)
        before, after = intervention.classpaths(work, args.centres, args.sort_source)
        records, titles = intervention.structure_input(args.sdf, work)
        stock = dict(intervention.labels(work, before, records, titles))
        candidate = dict(intervention.labels(work, after, records, titles))
        observed = {}
        for i in range(0, len(raw), 6):
            batch = work / f"jmol-{i}"
            batch.mkdir()
            observed.update(jmol_read(dict(list(raw.items())[i:i+6]), args.jmol.resolve(),
                                      args.sources.resolve(), batch))
        strict, traces = [], []
        changes = []
        for left, right, trans in CASES:
            name = title(left, right, trans)
            mol, _ = coordinate_mol(raw[name])
            check(atom_table(mol), atom_table(model))
            check(bond_table(mol), bond_table(model))
            check(CalcMolFormula(mol), "C31H46Cl8F8")
            check(mol.GetRingInfo().NumRings(), 0)
            check(geometry_passes(mol, alkene_torsions(mol)), True)
            angle = abs(GetDihedralDeg(mol.GetConformer(), 0, sites[1], sites[2], sites[5]))
            check(angle > 165 if trans else angle < 15, True)
            coordinates = mol.GetConformer().GetPositions()
            distances = np.linalg.norm(coordinates[:, None] - coordinates[None, :], axis=-1)
            separation = distances[Chem.GetDistanceMatrix(mol) > 2].min()
            rd = labels(mol)
            check(rd, labels(reference(left, right, trans)[0]))
            check(stock[name], encode(rd))
            direct = sign(left, right)
            staged = sign((left.count("1"), left), (right.count("1"), right))
            baseline, inherited = letter(staged, trans), letter(direct, trans)
            expected_candidate = dict(rd)
            for idx in (sites[1], sites[2]):
                check(rd.get(idx, "-"), baseline)
                if direct:
                    expected_candidate[idx] = inherited
            check(candidate[name], encode(expected_candidate))
            for i in range(mol.GetNumAtoms()):
                check(observed[name, i][0], expected_candidate.get(i, "-"))
            check(observed[name, sites[2]][1], "4a" if direct else "-")
            check(observed[name, sites[1]][1], "1a" if direct else "-")
            for side, word in ((0, left), (100, right)):
                for i, bit in enumerate(word):
                    check(class_rank(rd.get(sites[10 + side + i], "-")), int(bit))
            if direct:
                strict.append(raw[name] + "$$$$\n")
                traces.append([((sites[2], sites[5], sites[105]), baseline, [0, 0, 0, 0, staged])])
            if direct != staged:
                changes.append(name)
            rows.append((name, left, right, "trans" if trans else "cis", f"{angle:.4f}",
                         f"{separation:.4f}", staged, direct, baseline, baseline, inherited,
                         observed[name, sites[2]][0], observed[name, sites[2]][1],
                         encode(rd), candidate[name]))
        check(changes, ["L011-R100-1", "L100-R011-1", "L011-R100-0"])
        # Equal arms have no configured C=C. Query the live target on strict records.
        trace_file = work / "strict.sdf"
        trace_file.write_text("".join(strict))
        check_stock_comparisons(trace_file, args.centres.resolve(), traces)
    if args.table:
        with args.table.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerow(("record", "left", "right", "methyl_relative_to_left",
                             "absolute_torsion_deg", "minimum_separation_gt_two_bonds_A",
                             "stock_rule4a_sign", "inherited_sign", "rdkit", "stock_centres",
                             "candidate_centres", "jmol", "jmol_fork_rule", "rdkit_stock_vector",
                             "candidate_jmol_vector"))
            writer.writerows(rows)
    print("Checked 64 ordered binary row pairs, eight identical-arm ties, and the reciprocal "
          "011/100 geometry. Measured 57 strict stock Rule 4a prefixes and all four readers.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("sdf", "centres", "sort-source", "jmol", "sources"):
        cli.add_argument("--" + arg, required=True, type=Path)
    cli.add_argument("--table", type=Path)
    measure(cli.parse_args())
