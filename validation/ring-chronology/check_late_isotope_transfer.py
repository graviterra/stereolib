"""Replay Rule 4a isotope reversals at tetrahedral and endocyclic alkene targets.

Atom-map numbers construct the arms; they are cleared before isotope edits or
priority evaluation. All stored atom indices are zero-based. Both members of
each pair inherit the same explicit-H drawing and configured stereochemistry.
"""
import argparse
import csv
import os
import subprocess
import sys
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_hanson_duplicate_history import JAR_SHA256, java, read_labels
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler, rdDepictor
from rdkit.Geometry import Point2D

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from fresh_isotope_priority import compare_carriers


def fork_arm(side, swap, three_classes=False):
    def family(tag, extension, second_pair):
        def donor(first_hand, next_hand):
            tail = f"[C{next_hand}H](C){extension}" if three_classes else extension
            return f"[C{first_hand}H](C){tail}"
        return f"[C@H:{tag}]({donor('@', '@')}){donor(*second_pair)}"

    if three_classes:
        # A right-hand pair of diastereomeric donors makes its parent chiral.
        junior = family(11 + side, "CC", ("@", "@@" if side else "@"))
        senior = family(21 + side, "C1CC1", ("@", "@") if side else ("@@", "@@"))
    else:
        junior = family(11 + side, "CC", ("@@" if (side == 0) != swap else "@", "@"))
        senior = family(21 + side, "C1CC1", ("@@" if (side == 1) != swap else "@", "@"))
    return f"[C@H:{31 + side}]({junior}){senior}"


def drawing(length, reverse, swap, three_classes=False):
    left, right = (fork_arm(side, swap, three_classes) for side in (0, 1))
    if length:
        second_slash = "/" if reverse else "\\"
        spacer = "C" * (length - 5)
        smiles = (f"C7/[CH:50]=[C:51]8{second_slash}[C@H:41]({left}){spacer}"
                  f"[C@H:43]7{spacer}[C@@H:42]8{right}")
    else:
        hand = "@@" if reverse else "@"
        smiles = f"C[C{hand}H:1]({left}){right}"

    mol = Chem.MolFromSmiles(smiles)
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in mol.GetAtoms() if a.GetAtomMapNum()}
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
        assert atom.GetAtomicNum() == 6 and atom.GetDegree() <= 3
    mol = Chem.AddHs(mol)
    if length:
        bond = mol.GetBondBetweenAtoms(sites[50], sites[51])
        sizes = [len(r) for r in mol.GetRingInfo().BondRings() if bond.GetIdx() in r]
        assert min(sizes) == length
        side = -1 if reverse else 1
        fixed = {0: Point2D(-1, 1), sites[50]: Point2D(0, 0), sites[51]: Point2D(1.4, 0),
                 sites[41]: Point2D(2.3, 1.2 * side), sites[42]: Point2D(2.3, -1.2 * side)}
        rdDepictor.Compute2DCoords(mol, coordMap=fixed, forceRDKit=True)
    else:
        fixed = {}
        # Draw without terminal H first, then place them around this skeleton.
        mol = Chem.RemoveHs(mol)
        rdDepictor.Compute2DCoords(mol, forceRDKit=True)
        mol = Chem.AddHs(mol, addCoords=True)
    separate_overlaps(mol, tuple(fixed))
    return mol, sites


def separate_overlaps(mol, fixed):
    """Separate coincident points while retaining wedges and the anchored C=C rays."""
    conf = mol.GetConformer()
    initial = conf.GetPositions()[:, :2].copy()
    xy = initial.copy()
    i, j = np.triu_indices(len(xy), 1)
    original_distance = np.linalg.norm(initial[i] - initial[j], axis=1)
    # Local bonds and neighbour-neighbour distances keep the original angles.
    bonds_apart = Chem.GetDistanceMatrix(mol)[i, j]
    stiffness = np.select([bonds_apart == 1, bonds_apart == 2], [1.2, 0.7], default=0.0)
    for _ in range(130):
        delta = xy[i] - xy[j]
        distance = np.linalg.norm(delta, axis=1)
        direction = delta / np.maximum(distance, 1e-7)[:, None]
        coincident = distance < 1e-7
        angles = 11.171 * i[coincident] + 12.209 * j[coincident]
        direction[coincident] = np.column_stack((np.cos(angles), np.sin(angles)))
        repulsion = 0.8 * np.maximum(0.65 - distance, 0)
        push = direction * (repulsion - stiffness * (distance - original_distance))[:, None]
        movement = np.column_stack([np.bincount(i, weights=component, minlength=len(xy))
                                    - np.bincount(j, weights=component, minlength=len(xy))
                                    for component in push.T])
        movement -= 0.025 * (xy - initial)
        movement[list(fixed)] = 0
        xy += 0.12 * movement
    assert np.linalg.norm(xy[i] - xy[j], axis=1).min() > 0.15
    for atom, (x, y) in enumerate(xy):
        conf.SetAtomPosition(atom, (x, y, 0))


def isotope_form(base, sites, element, marks=(11, 12)):
    mol = Chem.Mol(base)
    for tag in marks:
        carbon = mol.GetAtomWithIdx(sites[tag])
        hydrogen, = (a for a in carbon.GetNeighbors() if a.GetAtomicNum() == 1)
        if element == "C":
            carbon.SetIsotope(13)
        else:
            hydrogen.SetIsotope(2)
    return mol


def labels(mol):
    for entry in [*mol.GetAtoms(), *mol.GetBonds()]:
        if entry.HasProp("_CIPCode"):
            entry.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    result = {a.GetIdx(): a.GetProp("_CIPCode") for a in mol.GetAtoms() if a.HasProp("_CIPCode")}
    for bond in mol.GetBonds():
        if bond.HasProp("_CIPCode"):
            for i in (bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()):
                result[i] = bond.GetProp("_CIPCode")
    return result


def encode(result):
    return " ".join(f"{i + 1}{value}" for i, value in sorted(result.items()))


def check_stock_comparisons(sdf, jar, records, output=None):
    """Check each actual comparison in its requested direction and rule order."""
    source = Path(__file__).with_name("LateIsotopeTrace.java")
    requests = [" ".join(":".join(map(str, sites)) for sites, _, _ in row) for row in records]
    env = {k: v for k, v in os.environ.items()
           if k not in {"CLASSPATH", "_JAVA_OPTIONS", "JAVA_TOOL_OPTIONS", "JDK_JAVA_OPTIONS"}}
    with TemporaryDirectory() as classes:
        java("-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", jar, "-d", classes, source)
        command = ["java", "-Xmx256m", "-cp", os.pathsep.join((classes, str(jar))),
                   "com.simolecule.centres.LateIsotopeTrace", str(sdf)]
        observed = subprocess.run(command, input="\n".join(requests) + "\n", check=True,
                                  capture_output=True, text=True, timeout=90, env=env).stdout
    expected = [(i, *sites, letter, values) for i, row in enumerate(records) for sites, letter, values in row]
    for line, row in zip(observed.splitlines(), expected, strict=True):
        *indices, letter, prefix = line.split("\t")
        assert (*map(int, indices), letter, list(map(int, prefix.split(",")))) == row, (line, row)
    if output:
        output.write_text("record\tfocus\tleft\tright\tdescriptor\trule_prefix\n" + observed)


def study(sdf, table, jar, prefixes=None):
    expected = {}
    rows = []
    traces = []
    settings = [(0, reverse, swap) for reverse, swap in product((False, True), repeat=2)]
    settings.extend((length, reverse, False) for length, reverse in product((8, 9, 10), (False, True)))
    cases = [(n, flip, swap, False) for n, flip, swap in settings]
    cases.extend((n, flip, False, True) for n, flip in product((0, 8, 9, 10), (False, True)))
    with Chem.SDWriter(str(sdf)) as out:
        for length, reverse, swap, three_classes in cases:
            base, sites = drawing(length, reverse, swap, three_classes)
            marks = (21, 22) if three_classes else (11, 12)
            target = sites[51] if length else sites[1]
            arms = (sites[41], sites[42]) if length else (sites[31], sites[32])
            pair = []
            for element in ("C", "H"):
                mol = isotope_form(base, sites, element, marks)
                result = labels(mol)
                for side in (0, 1):
                    ports = (sites[21 + side], sites[11 + side])
                    early = compare_carriers(mol, sites[31 + side], ports, zero_duplicate_mass=True)
                    assert (early.rule, early.sign, early.first.sphere) == ("1a", 1, 5 if three_classes else 4)
                if three_classes:
                    # Checked in order A-left, A-right, B-left, B-right.
                    assert [result.get(sites[tag]) for tag in (11, 12, 21, 22)] == [None, "S", "s", None]
                else:
                    for side in (0, 1):
                        for tag, active in ((11, (side == 0) != swap), (21, (side == 1) != swap)):
                            assert result.get(sites[tag + side]) == ("s" if active else None)
                letter = result[target]
                flip = reverse ^ swap ^ (element == "H")
                assert letter == (("E" if flip else "Z") if length else ("R" if flip else "S"))
                name = f"{'ring'+str(length) if length else 'tetra'}-flip{int(reverse)}-swap{int(swap)}-{element}"
                if three_classes:
                    name = "three-classes-" + name
                mol.SetProp("_Name", name)
                mol.SetProp("FOCUS_ZERO_BASED", str(target))
                mol.SetProp("ARMS_ZERO_BASED", " ".join(map(str, arms)))
                out.write(mol)
                expected[name] = encode(result)
                rows.append((name, length, target, *arms, sites[marks[0]], sites[marks[1]], element, letter, expected[name]))
                left_sign = -1 if swap ^ (element == "H") else 1
                record = [((target, *arms), letter, [0, 0, 0, 0, left_sign])]
                if length:
                    other = sites[50]
                    hydrogen, = (a.GetIdx() for a in mol.GetAtomWithIdx(other).GetNeighbors()
                                 if a.GetAtomicNum() == 1)
                    record.append(((other, 0, hydrogen), letter, [1]))
                traces.append(record)
                pair.append(result)
            differences = {i for i in pair[0].keys() | pair[1].keys() if pair[0].get(i) != pair[1].get(i)}
            assert differences == ({sites[50], target} if length else {target})
            if not length:
                assert len(pair[0]) == (21 if three_classes else 13)
    recovered = {m.GetProp("_Name"): encode(labels(m)) for m in Chem.SDMolSupplier(str(sdf), removeHs=False)}
    assert recovered == expected and len(expected) == 36
    if jar:
        if sha256(Path(jar).read_bytes()).hexdigest() != JAR_SHA256:
            raise ValueError("Expected the pinned Centres 1.0 jar")
        assert read_labels(jar, sdf, len(expected)) == expected
        check_stock_comparisons(sdf, jar, traces, prefixes)
    if table:
        with table.open("w", newline="") as out:
            writer = csv.writer(out, delimiter="\t", lineterminator="\n")
            writer.writerow(("model", "shortest_alkene_ring", "focus", "left", "right", "mark_left",
                             "mark_right", "labelled_element", "descriptor", "one_based_full_labels"))
            writer.writerows(rows)
    return rows


if __name__ == "__main__":
    if not __debug__ or rdBase.rdkitVersion != "2025.09.6":
        raise SystemExit("Use RDKit 2025.09.6 with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--structures", type=Path)
    cli.add_argument("--output", type=Path)
    cli.add_argument("--centres-jar", default=os.environ.get("CENTRES_JAR"))
    cli.add_argument("--prefixes", type=Path, help="save observed signed rule prefixes (requires Centres)")
    args = cli.parse_args()
    if args.prefixes and not args.centres_jar:
        cli.error("--prefixes requires --centres-jar or CENTRES_JAR")
    with TemporaryDirectory() as tmp:
        study(args.structures or Path(tmp) / "reversals.sdf", args.output, args.centres_jar, args.prefixes)
    print("Six tetrahedral and twelve endocyclic alkene reversals; all other assigned sites invariant in each pair.")
