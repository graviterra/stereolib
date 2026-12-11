"""Replay both placements of the 022/200 ordinary/absent rows on C102H192.

The two explicit-H coordinate records use the same constitution and the same
side of the C=C for the K and left carriers. Each reported atom index in the
site table is zero-based. Jmol reads every carbon independently.
"""

import argparse
import csv
import re
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula
from rdkit.Chem.rdMolTransforms import GetDihedralDeg

from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import check
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table, bond_table
from check_late_isotope_transfer import check_stock_comparisons, encode, labels
from check_three_child_class_census import CHILDREN, constitution, drawing
from check_unmarked_fork_census import class_rank
from refine_endocyclic_rule4a_coordinates import alkene_torsions, geometry_passes

import centres_rule4a_inheritance as intervention


def run(args):
    if not __debug__:
        raise ValueError("The primary comparison tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    sites = constitution()
    cases = {
        "ring9-L022-R200-flip0": ((0, 2, 2), (2, 0, 0), "Z", "E", 1),
        "ring9-L200-R022-flip0": ((2, 0, 0), (0, 2, 2), "E", "Z", -1),
    }
    raw = blocks(args.sdf)
    check(set(raw), set(cases))
    observed = read_jmol(args.sdf, args.jmol, args.sources)
    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        before, after = intervention.classpaths(work, args.centres, args.sort_source)
        records, titles = intervention.structure_input(args.sdf, work)
        stock = dict(intervention.labels(work, before, records, titles))
        candidate = dict(intervention.labels(work, after, records, titles))

    traces, rows = [], []
    near, far, left_atom, right_atom = (sites[i] for i in (51, 50, 41, 42))
    for key, block in raw.items():
        left, right, stock_letter, direct_letter, stock_sign = cases[key]
        mol, _ = coordinate_mol(block)
        smiles = re.sub(r":\d+(?=\])", "", drawing(left, right))
        reference = Chem.AddHs(Chem.MolFromSmiles(smiles))
        check(atom_table(mol), atom_table(reference))
        check(bond_table(mol), bond_table(reference))
        check((CalcMolFormula(mol), mol.GetNumAtoms(), mol.GetNumBonds()), ("C102H192", 294, 299))
        check(geometry_passes(mol, alkene_torsions(mol)), True)
        (cos_left, cos_right), neighbors = carrier_cosines(mol, sites)
        check(cos_left > .99 and cos_right < -.99, True)
        theta = abs(GetDihedralDeg(mol.GetConformer(), neighbors[6], far, near, left_atom))
        xyz = mol.GetConformer().GetPositions()
        distance = np.linalg.norm(xyz[:, None] - xyz[None, :], axis=-1)
        min_separation = distance[Chem.GetDistanceMatrix(mol) > 2].min()
        rd = labels(mol)
        check(rd, labels(reference))
        check(stock[key], encode(rd))
        check(any(x in ("r", "s") for x in rd.values()), False)
        for side, ranks in enumerate((left, right)):
            values = [class_rank(rd.get(sites[tag + side], "-")) for tag, _ in CHILDREN]
            check(tuple(values), ranks)
        check((rd[near], rd[far]), (stock_letter, stock_letter))
        changed = {**rd, near: direct_letter, far: direct_letter}
        check(candidate[key], encode(changed))
        for atom in mol.GetAtoms():
            i = atom.GetIdx()
            if atom.GetAtomicNum() == 6:
                check(observed[key][i][0], changed.get(i, "-"))
        check((observed[key][near][1], observed[key][far][1]), ("4a", "1a"))
        traces.append([((near, left_atom, right_atom), stock_letter, [0, 0, 0, 0, stock_sign]),
                       ((far, neighbors[6], neighbors[1]), stock_letter, [1])])
        for i, (jmol, rule) in observed[key].items():
            rows.append((key, i, rd.get(i, "-"), rd.get(i, "-"), changed.get(i, "-"), jmol, rule))
        print(f"{key}: stock {stock_letter}, candidate/Jmol {direct_letter}, "
              f"K-left torsion {theta:.3f} deg, minimum separation (>2 bonds) {min_separation:.3f} Å")

    check_stock_comparisons(args.sdf.resolve(), args.centres.resolve(), traces, args.prefixes)
    if args.table:
        with args.table.open("w", newline="") as output:
            writer = csv.writer(output, delimiter="\t", lineterminator="\n")
            writer.writerow(("record", "atom", "rdkit", "stock", "candidate", "jmol", "jmol_rule"))
            writer.writerows(rows)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ("sdf", "centres", "sort-source", "jmol", "sources"):
        cli.add_argument("--" + option, required=True, type=Path)
    cli.add_argument("--table", type=Path)
    cli.add_argument("--prefixes", type=Path)
    run(cli.parse_args())
