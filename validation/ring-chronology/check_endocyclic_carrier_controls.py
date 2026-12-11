"""Force either ring path to win by labelling its directly attached carbon-13.

Uses the original explicit-H coordinates. Independently read the two physical
carrier sides perpendicular to C=C, then check both toolkit labels and the
signed stock primary comparisons against those geometric predictions.
"""
import argparse
import csv
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_hanson_duplicate_history import JAR_SHA256, check, read_labels
from check_late_isotope_transfer import check_stock_comparisons, drawing, encode, labels
from rdkit import Chem, rdBase


def carrier_cosines(mol, sites):
    near, far = sites[51], sites[50]
    left, right = sites[41], sites[42]
    bond = mol.GetBondBetweenAtoms(near, far)
    check(bond.GetBondType(), Chem.BondType.DOUBLE)
    check({a.GetIdx() for a in mol.GetAtomWithIdx(near).GetNeighbors()}, {left, right, far})
    neighbors = {a.GetAtomicNum(): a.GetIdx() for a in mol.GetAtomWithIdx(far).GetNeighbors()
                 if a.GetIdx() != near}
    check(set(neighbors), {1, 6})
    check(mol.GetAtomWithIdx(far).GetDegree(), 3)
    xyz = mol.GetConformer().GetPositions()
    axis = xyz[far] - xyz[near]
    length = np.linalg.norm(axis)
    if not length > 0.1:
        raise ValueError("Degenerate alkene axis")
    axis /= length

    def projected(start, end):
        ray = xyz[end] - xyz[start]
        ray -= np.dot(ray, axis) * axis
        length = np.linalg.norm(ray)
        if not length > 0.1:
            raise ValueError("Degenerate projected carrier")
        return ray / length

    far_ray = projected(far, neighbors[6])
    cosines = [float(far_ray @ projected(near, i)) for i in (left, right)]
    # Require a margin of at least 30 degrees from the 90-degree boundary.
    if not all(abs(v) > 0.5 for v in cosines) or cosines[0] * cosines[1] >= 0:
        raise ValueError(f"Ambiguous carrier sides {cosines}")
    return cosines, neighbors


def forced_records(sdf, path):
    by_name = {}
    for size, flip, three in product((8, 9, 10), (0, 1), (False, True)):
        prefix = "three-classes-" if three else ""
        by_name[f"{prefix}ring{size}-flip{flip}-swap0-C"] = size, flip, three
    expected, queries, geometry = {}, [], {}
    with path.open("w") as out:
        for block in sdf.read_text().split("$$$$\n"):
            if not block:
                continue
            lines = block.splitlines()
            parent = lines[0]
            if parent.endswith("-H"):
                continue
            size, flip, three = by_name.pop(parent)
            _, sites = drawing(size, flip, False, three)
            mol = Chem.MolFromMolBlock(block, removeHs=False)
            if mol is None or not mol.GetConformer().Is3D():
                raise ValueError(f"Invalid 3D parent {parent}")
            n, b = mol.GetNumAtoms(), mol.GetNumBonds()
            check({int(line[39:42]) for line in lines[4:4+n]}, {0})
            check({int(line[9:12]) for line in lines[4+n:4+n+b]}, {0})
            isotopes = {a.GetIdx(): a.GetIsotope() for a in mol.GetAtoms() if a.GetIsotope()}
            tags = (21, 22) if three else (11, 12)
            check(isotopes, {sites[tag]: 13 for tag in tags})
            cosines, far = carrier_cosines(mol, sites)
            check(cosines[0] > 0, not flip)
            for side, tag in enumerate((41, 42)):
                name = parent + ("-force-L" if side == 0 else "-force-R")
                carrier = sites[tag]
                end = lines.index("M  END")
                control = [name, *lines[1:end], f"M  ISO  1{carrier+1:4d}  13", "M  END"]
                record = "\n".join(control) + "\n"
                out.write(record + "$$$$\n")
                edited = Chem.MolFromMolBlock(record, removeHs=False)
                seen = {a.GetIdx(): a.GetIsotope() for a in edited.GetAtoms() if a.GetIsotope()}
                check(seen, {**isotopes, carrier: 13})
                Chem.RemoveStereochemistry(edited)
                Chem.AssignStereochemistryFrom3D(edited, replaceExistingTags=True)
                result = labels(edited)
                letter = "Z" if cosines[side] > 0 else "E"
                check((result.get(sites[50]), result.get(sites[51])), (letter, letter))
                expected[name] = encode(result)
                geometry[name] = sites[50], sites[51], carrier, cosines[side], letter
                queries.append([((sites[51], sites[41], sites[42]), letter, [0, 0, 1-2*side]),
                                ((sites[50], far[6], far[1]), letter, [1])])
    check(by_name, {})
    return expected, queries, geometry


def replay(sdf, centres, jmol, sources, table):
    from check_late_isotope_endocyclic_3d import read_jmol

    if not __debug__:
        raise ValueError("The signed comparison tracer requires Python assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    check(sha256(centres.read_bytes()).hexdigest(), JAR_SHA256)
    with TemporaryDirectory() as tmp:
        controls = Path(tmp) / "controls.sdf"
        expected, queries, geometry = forced_records(sdf, controls)
        check(read_labels(centres.resolve(), controls, 24), expected)
        check_stock_comparisons(controls, centres.resolve(), queries)
        observed = read_jmol(controls, jmol, sources)
        check(set(observed), set(expected))
    with table.open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(("model", "marked_carbon_zero_based", "carrier_cosine", "geometric_EZ",
                         "rdkit", "centres", "jmol"))
        for name, (far, near, carrier, cosine, letter) in geometry.items():
            ends = tuple(observed[name][i][0] for i in (far, near))
            check(ends, (letter, letter))
            check((observed[name][far][1], observed[name][near][1]), ("1a", "2"))
            writer.writerow((name, carrier, f"{cosine:.6f}", letter, letter, letter, ends[0]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("sdf", "centres", "jmol", "sources", "output"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    replay(args.sdf, args.centres, args.jmol, args.sources, args.output)
    print("Verified reciprocal early-priority controls in 24 structures.")
