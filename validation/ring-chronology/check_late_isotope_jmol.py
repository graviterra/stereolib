"""Replay the two saturated Rule 4a isotope pairs in 3D using RDKit, Centres and Jmol.

The archived ETKDGv3 conformers (seeds 17 and 35, MMFF relaxation) have no
stereo parities or wedges. Each isotope pair shares every printed coordinate.
"""

import argparse
import re
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_hanson_duplicate_history import JAR_SHA256, check, java, read_labels
from check_late_isotope_transfer import drawing, encode, isotope_form, labels
from rdkit import Chem, rdBase

JMOL = "6d760b21af0c87ba5e6b6304f7c37b96f7412700a40e07b524402cc22914cf07"
SOURCES = "6298864075f2aa2502b676219db455ba5da4f1f324d22355ae83dfb29b927ae9"
LAUNCHER = "org/openscience/jmol/app/JmolData.java"
LAUNCHER_SHA256 = "159385595e2936abe9373c4ef5e61f95a406860fb5054b42a51d30a5bb9e3423"
NAMES = ("classes2-C", "classes2-H", "classes3-C", "classes3-H")
FORMULAS = ("H 82 C 42 13C 2", "H 80 C 44 D 2", "H 114 C 58 13C 2", "H 112 C 60 D 2")


def atom_table(mol):
    return [(a.GetAtomicNum(), a.GetIsotope()) for a in mol.GetAtoms()]


def bond_table(mol):
    return [(b.GetBeginAtomIdx(), b.GetEndAtomIdx(), b.GetBondType()) for b in mol.GetBonds()]


def read_coordinates(sdf):
    blocks = sdf.read_text().split("$$$$\n")
    check(blocks.pop(), "")
    check(tuple(block.splitlines()[0] for block in blocks), NAMES)
    inputs = {}
    first = {}
    for name, block in zip(NAMES, blocks, strict=True):
        lines = block.splitlines()
        check(lines[1][20:22], "3D")
        atom_count, bond_count = int(lines[3][:3]), int(lines[3][3:6])
        atoms = lines[4:4 + atom_count]
        bonds = lines[4 + atom_count:4 + atom_count + bond_count]
        check({int(line[39:42]) for line in atoms}, {0})
        check({int(line[9:12]) for line in bonds}, {0})
        xyz = [line[:30] for line in atoms]
        family, isotope = name.split("-")
        if isotope == "C":
            first[family] = xyz
        else:
            check(xyz, first[family])

        mol = Chem.MolFromMolBlock(block, removeHs=False)
        if mol is None or not mol.GetConformer().Is3D():
            raise ValueError(f"Unreadable three-dimensional molecule {name}")
        ternary = family == "classes3"
        base, sites = drawing(0, False, False, ternary)
        reference = isotope_form(base, sites, isotope, (21, 22) if ternary else (11, 12))
        check(atom_table(mol), atom_table(reference))
        check(bond_table(mol), bond_table(reference))
        Chem.RemoveStereochemistry(mol)
        Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
        observed = labels(mol)
        check(observed, labels(reference))
        carbons = [a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6]
        inputs[name] = block, carbons, observed
    return inputs


def measure_jmol(work, inputs, jar, sources):
    with ZipFile(sources) as archive:
        launcher_bytes = archive.read(LAUNCHER)
    check(sha256(launcher_bytes).hexdigest(), LAUNCHER_SHA256)
    launcher = work / LAUNCHER
    launcher.parent.mkdir(parents=True)
    launcher.write_bytes(launcher_bytes)
    commands = []
    for name, (block, carbons, _) in inputs.items():
        path = work / (name + ".mol")
        path.write_text(block)
        commands.extend((f'load "{path}"', "set cipRule6Full false", "calculate chirality",
                         f'print "FORMULA {name} " + {{*}}.find("MF")',
                         f'print "RULE {name} " + {{atomno=2}}.cipRule'))
        for i in carbons:
            commands.append(f'print "ATOM {name} {i} [" + {{atomno={i+1}}}.chirality + "]"')
    script = work / "read.spt"
    script.write_text("\n".join([*commands, 'print "COMPLETE"', ""]))
    log = java("-Djava.awt.headless=true", "-cp", jar, launcher, "-nos", script)
    lines = log.splitlines()
    check(lines.count("COMPLETE"), 1)
    check("script ERROR" in log, False)
    check(any(line.startswith("Jmol Version: 14.29.17 ") for line in lines), True)
    check([line for line in lines if line.startswith("FORMULA ")],
          [f"FORMULA {name} {formula}" for name, formula in zip(NAMES, FORMULAS, strict=True)])
    check([line for line in lines if line.startswith("RULE ")], [f"RULE {n} 4a" for n in NAMES])
    observed = {}
    for name, index, descriptor in re.findall(r"^ATOM (\S+) (\d+) \[([RSrs]?)\]$", log, re.M):
        key = name, int(index)
        if key in observed:
            raise ValueError(f"Repeated Jmol reading at {key}")
        observed[key] = descriptor or "-"
    check(set(observed), {(name, i) for name, (_, carbons, _) in inputs.items() for i in carbons})
    return observed


def replay(sdf, centres, jmol, sources):
    check(rdBase.rdkitVersion, "2025.09.6")
    for path, digest in ((centres, JAR_SHA256), (jmol, JMOL), (sources, SOURCES)):
        check(sha256(path.read_bytes()).hexdigest(), digest)
    inputs = read_coordinates(sdf)
    stock = read_labels(centres.resolve(), sdf.resolve(), len(inputs))
    check(stock, {name: encode(result) for name, (_, _, result) in inputs.items()})
    with TemporaryDirectory() as tmp:
        independent = measure_jmol(Path(tmp), inputs, jmol.resolve(), sources)
    rows = ["model\tatom_zero_based\trdkit\tcentres\tjmol\tjmol_focus_rule"]
    for name, (_, carbons, result) in inputs.items():
        for i in carbons:
            reference = result.get(i, "-")
            observed = independent[name, i]
            expected = ("R" if name.startswith("classes2") else "S") if i == 1 else reference
            check(observed, expected)
            rows.append("\t".join((name, str(i), reference, reference, observed, "4a" if i == 1 else "-")))
    return "\n".join(rows) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("sdf", "expected", "centres", "jmol", "sources"):
        parser.add_argument("--" + option, type=Path, required=True)
    args = parser.parse_args()
    table = replay(args.sdf, args.centres, args.jmol, args.sources)
    check(table, args.expected.read_text())
    print("Verified 208 carbon readings, including all 204 supporting readings and four Rule 4a targets.")
