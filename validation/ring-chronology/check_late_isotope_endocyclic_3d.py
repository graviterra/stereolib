"""Measure parity-free endocyclic isotope-transfer witnesses with three pinned readers.

All indices in the table are zero-based. Jmol stores the bond descriptor on
both terminals and stores the rule deciding the local priority on each end.
"""
import argparse
import csv
import io
import re
from collections import Counter
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from check_hanson_duplicate_history import JAR_SHA256, check, java, read_labels
from check_late_isotope_jmol import (
    JMOL,
    LAUNCHER,
    LAUNCHER_SHA256,
    SOURCES,
    atom_table,
    bond_table,
)
from check_late_isotope_transfer import drawing, encode, isotope_form, labels
from rdkit import Chem, rdBase
from rdkit.Chem import AllChem


def blocks(sdf):
    entries = sdf.read_text().split("$$$$\n")
    check(entries.pop(), "")
    result = {}
    for block in entries:
        name = block.splitlines()[0]
        if name in result or not re.fullmatch(r"[A-Za-z0-9_-]+", name):
            raise ValueError(f"Duplicate or invalid model name {name!r}")
        result[name] = block
    return result


def coordinate_mol(block):
    lines = block.splitlines()
    check(lines[1][20:22], "3D")
    check(lines[3].endswith("V2000"), True)
    count, bonds = int(lines[3][:3]), int(lines[3][3:6])
    atoms = lines[4:4+count]
    check({int(line[39:42]) for line in atoms}, {0})
    check({int(line[9:12]) for line in lines[4+count:4+count+bonds]}, {0})
    mol = Chem.MolFromMolBlock(block, removeHs=False)
    if mol is None or not mol.GetConformer().Is3D():
        raise ValueError(f"Unreadable 3D molecule {lines[0]}")
    metadata = lines[4+count+bonds:]
    check(metadata[-1], "M  END")
    check(all(line.startswith("M  ISO ") for line in metadata[:-1]), True)
    check({(a.GetFormalCharge(), a.GetNumRadicalElectrons(), a.GetAtomMapNum())
           for a in mol.GetAtoms()}, {(0, 0, 0)})
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
    return mol, [line[:30] for line in atoms]


def read_jmol(sdf, jar, sources):
    """Return every carbon's (descriptor, rule), with '-' denoting an empty field."""
    for path, digest in ((jar, JMOL), (sources, SOURCES)):
        check(sha256(path.read_bytes()).hexdigest(), digest)
    with ZipFile(sources) as archive:
        launcher_bytes = archive.read(LAUNCHER)
    check(sha256(launcher_bytes).hexdigest(), LAUNCHER_SHA256)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        launcher = work / LAUNCHER
        launcher.parent.mkdir(parents=True)
        launcher.write_bytes(launcher_bytes)
        commands = []
        keys, formulas = set(), {}
        for name, block in blocks(sdf).items():
            path = work / (name + ".mol")
            path.write_text(block)
            mol, _ = coordinate_mol(block)
            elements = Counter(atom_table(mol))
            formula = []
            for key, symbol in [((1, 0), "H"), ((6, 0), "C"), ((6, 13), "13C"), ((1, 2), "D")]:
                if count := elements.pop(key, 0):
                    formula.extend((symbol, str(count)))
            check(elements, {})
            formulas[name] = " ".join(formula)
            commands.extend((f'load "{path}"', "set cipRule6Full false", "calculate chirality",
                             f'print "FORMULA {name} " + {{*}}.find("MF")'))
            for atom in mol.GetAtoms():
                if atom.GetAtomicNum() == 6:
                    i = atom.GetIdx()
                    keys.add((name, i))
                    select = f"{{atomno={i+1}}}"
                    commands.append(f'print "ATOM {name} {i} [" + {select}.chirality + "][" + {select}.cipRule + "]"')
        script = work / "read.spt"
        script.write_text("\n".join([*commands, 'print "COMPLETE"', ""]))
        log = java("-Djava.awt.headless=true", "-cp", jar.resolve(), launcher, "-nos", script)
    lines = log.splitlines()
    check(lines.count("COMPLETE"), 1)
    check("script ERROR" in log, False)
    check(any(line.startswith("Jmol Version: 14.29.17 ") for line in lines), True)
    check([s for s in lines if s.startswith("FORMULA ")],
          [f"FORMULA {name} {formula}" for name, formula in formulas.items()])
    result = {name: {} for name in formulas}
    for name, index, desc, rule in re.findall(r"^ATOM (\S+) (\d+) \[([^\]]*)\]\[([^\]]*)\]$", log, re.MULTILINE):
        key = name, int(index)
        keys.remove(key)
        result[name][key[1]] = (desc or "-", rule or "-")
    check(keys, set())
    return result


def make_controls(work):
    """Seeded positive alkene geometries, a terminal tie, and a ring-cutoff pair."""
    examples = {"cis-butene": "C/C=C\\C", "trans-butene": "C/C=C/C", "propene": "C=CC",
                "cycloheptene": "C1=CCCCCC1", "cis-cyclooctene": "C1=C/CCCCCC\\1"}
    sdf = work / "controls.sdf"
    with sdf.open("w") as out:
        for name, smiles in examples.items():
            mol = Chem.AddHs(Chem.MolFromSmiles(smiles))
            params = AllChem.ETKDGv3()
            params.randomSeed = 17
            check(AllChem.EmbedMolecule(mol, params), 0)
            check(AllChem.MMFFOptimizeMolecule(mol, maxIters=500), 0)
            mol.SetProp("_Name", name)
            Chem.RemoveStereochemistry(mol)
            # The input to every reader contains coordinates and plain bonds only.
            lines = Chem.MolToMolBlock(mol).splitlines()
            start = 4 + mol.GetNumAtoms()
            for i in range(start, start + mol.GetNumBonds()):
                lines[i] = lines[i][:9] + "  0" + lines[i][12:]
            out.write("\n".join(lines) + "\n$$$$\n")
    return sdf


def append_rows(rows, name, mol, roles, rdkit, stock, jmol):
    check(stock, encode(rdkit))
    for atom in mol.GetAtoms():
        if atom.GetAtomicNum() == 6:
            i = atom.GetIdx()
            rows.append((name, i, roles.get(i, "supporting-carbon"),
                         rdkit.get(i, "-"), rdkit.get(i, "-"), *jmol[i]))


def measure_controls(work, centres, jmol, sources):
    from rdkit.Chem.rdMolTransforms import GetDihedralDeg

    sdf = make_controls(work)
    stock = read_labels(centres, sdf, 5)
    independent = read_jmol(sdf, jmol, sources)
    expected = {"cis-butene": "Z", "trans-butene": "E", "propene": "-",
                "cycloheptene": "-", "cis-cyclooctene": "Z"}
    rows = []
    for name, block in blocks(sdf).items():
        mol, _ = coordinate_mol(block)
        bond, = (b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE)
        a, b = bond.GetBeginAtom(), bond.GetEndAtom()
        ends = (a.GetIdx(), b.GetIdx())
        if name != "propene":
            outer = [next(n.GetIdx() for n in atom.GetNeighbors()
                          if n.GetAtomicNum() == 6 and n.GetIdx() not in ends) for atom in (a, b)]
            angle = abs(GetDihedralDeg(mol.GetConformer(), outer[0], *ends, outer[1]))
            check(angle > 150 if name == "trans-butene" else angle < 30, True)
        desc = expected[name]
        rdkit = labels(mol)
        check(rdkit, {} if desc == "-" else dict.fromkeys(ends, desc))
        for i, (reading, rule) in independent[name].items():
            check((reading, rule), (desc, "1a") if i in ends and desc != "-" else ("-", "-"))
        append_rows(rows, name, mol, dict.fromkeys(ends, "alkene-terminal"), rdkit, stock[name], independent[name])
    return rows


def measure(sdf, centres, jmol, sources, prefixes):
    from check_late_isotope_transfer import check_stock_comparisons

    check(rdBase.rdkitVersion, "2025.09.6")
    check(sha256(centres.read_bytes()).hexdigest(), JAR_SHA256)
    records = blocks(sdf)
    stock = read_labels(centres, sdf, 24)
    independent = read_jmol(sdf, jmol, sources)
    rows, traces = [], {}
    for length, reverse, ternary in product((8, 9, 10), (False, True), (False, True)):
        base, sites = drawing(length, reverse, False, ternary)
        other, focus = sites[50], sites[51]
        ends = {other: "CH-terminal", focus: "fork-terminal"}
        carbon_coordinates = None
        for element in ("C", "H"):
            name = ("three-classes-" if ternary else "") + f"ring{length}-flip{int(reverse)}-swap0-{element}"
            mol, coords = coordinate_mol(records[name])
            if element == "C":
                carbon_coordinates = coords
            else:
                check(coords, carbon_coordinates)
            reference = isotope_form(base, sites, element, (21, 22) if ternary else (11, 12))
            check(atom_table(mol), atom_table(reference))
            check(bond_table(mol), bond_table(reference))
            check(any(atom.GetAtomMapNum() for atom in mol.GetAtoms()), False)
            rdkit = labels(mol)
            check(rdkit, labels(reference))
            ref_letter = "E" if reverse ^ (element == "H") else "Z"
            jmol_letter = "Z" if reverse ^ ternary else "E"
            for i, (descriptor, rule) in independent[name].items():
                if i in ends:
                    check(rdkit[i], ref_letter)
                    check((descriptor, rule), (jmol_letter, "4a" if i == focus else "1a"))
                else:
                    check(descriptor, rdkit.get(i, "-"))
            append_rows(rows, name, mol, ends, rdkit, stock[name], independent[name])
            hydrogen, = (n.GetIdx() for n in mol.GetAtomWithIdx(other).GetNeighbors() if n.GetAtomicNum() == 1)
            traces[name] = [((focus, sites[41], sites[42]), ref_letter, [0, 0, 0, 0, 1 if element == "C" else -1]),
                            ((other, 0, hydrogen), ref_letter, [1])]
    check(set(records), set(traces))
    check_stock_comparisons(sdf, centres, [traces[name] for name in records], prefixes)
    return rows


def table(rows):
    output = io.StringIO()
    writer = csv.writer(output, delimiter="\t", lineterminator="\n")
    writer.writerow(("model", "atom_zero_based", "role", "rdkit", "centres", "jmol", "jmol_rule"))
    writer.writerows(rows)
    return output.getvalue()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    cli = argparse.ArgumentParser(description=__doc__)
    for option in ("sdf", "centres", "jmol", "sources"):
        cli.add_argument("--" + option, required=True, type=Path)
    for option in ("output", "controls-output", "prefixes"):
        cli.add_argument("--" + option, type=Path)
    args = cli.parse_args()
    main = measure(args.sdf.resolve(), args.centres.resolve(), args.jmol, args.sources, args.prefixes)
    with TemporaryDirectory() as tmp:
        controls = measure_controls(Path(tmp), args.centres.resolve(), args.jmol, args.sources)
    if args.output:
        args.output.write_text(table(main))
    if args.controls_output:
        args.controls_output.write_text(table(controls))
    print(f"Verified {len(main)} carbon readings in 24 endocyclic records, 48 stock rule prefixes "
          f"and {len(controls)} carbon readings in five geometry controls.")
