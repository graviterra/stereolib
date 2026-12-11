"""Compare 729 labelled stereo encodings on each of three tied-child ring constitutions.

Use the C102H192 census frame and donor configurations, replacing only terminal
groups. Rows are B,M,A encodings (ordered slots), not unique stereoisomers.
All molecular inputs lack maps and isotopes. Structure titles identify the slots.
"""
import argparse
import csv
import os
import re
import subprocess
from collections import Counter
from filecmp import cmp
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula

from check_hanson_duplicate_history import check, java
from check_late_isotope_transfer import compare_carriers, encode, labels
from check_three_child_class_census import CHILDREN, ROWS, drawing, name
from centres_rule4a_inheritance import classpaths, labels as java_labels, run_java, structure_input

SHAPES = {
    "top": ("C1CC1", "C1CC1", "CC"),
    "bottom": ("C1CC1", "CC", "CC"),
    "all": ("CC", "CC", "CC"),
}
CASES = tuple(product(ROWS, repeat=2))
HERE = Path(__file__).resolve().parent
FORMULAS = {"top": "C102H184", "bottom": "C98H184", "all": "C94H184"}
CLASSES = {"Unknown": 0, "null": 0, "ns": 0, "s": 1, "r": 1, "S": 2, "R": 2}
# Parent-class differences, opposite child-only comparisons, observed descriptor changes,
# subsequent Rule 4b decisions, subsequent Rule 5 decisions.
EXPECTED = {"top": (324, 60, 28, 44, 1), "bottom": (324, 90, 38, 44, 1),
            "all": (252, 0, 0, 92, 1)}


def model(tails, left, right):
    children = [(tag, tail) for (tag, _), tail in zip(CHILDREN, tails, strict=True)]
    return drawing(left, right, children=children)


def mapped_sites(shape):
    prototype = model(SHAPES[shape], ROWS[0], ROWS[0])
    return {a.GetAtomMapNum(): a.GetIdx() for a in Chem.MolFromSmiles(prototype).GetAtoms()
            if a.GetAtomMapNum()}


def prepare(shape, out):
    tails = SHAPES[shape]
    sites = mapped_sites(shape)
    inputs = out / "all.smi"
    rd = {}
    with inputs.open("w") as structures, (out / "rd.tsv").open("w") as records:
        records.write("model\tvector\n")
        for left, right in CASES:
            smi = re.sub(r":\d+(?=\])", "", model(tails, left, right))
            key = name(left, right)
            mol = Chem.MolFromSmiles(smi)
            check({(a.GetAtomicNum(), a.GetIsotope(), a.GetAtomMapNum()) for a in mol.GetAtoms()},
                  {(6, 0, 0)})
            if not rd:
                bond = mol.GetBondBetweenAtoms(sites[50], sites[51])
                check(min(len(r) for r in mol.GetRingInfo().BondRings() if bond.GetIdx() in r), 9)
                formula = CalcMolFormula(mol)
                check(formula, FORMULAS[shape])
                constitution = Chem.AddHs(mol)
            rd[key] = encode(labels(mol))
            structures.write(f"{smi}\t{key}\n")
            records.write(f"{key}\t{rd[key]}\n")
    with (out / "constitution.tsv").open("w") as table:
        table.write("shape\tformula\tside\ti\tj\trule\tsign\tsphere\n")
        for side in (0, 1):
            parent = sites[31 + side]
            for i, j in combinations(range(3), 2):
                pair = [sites[CHILDREN[k][0] + side] for k in (i, j)]
                result = compare_carriers(constitution, parent, pair)
                tied = tails[i] == tails[j]
                check((result.rule, result.sign, result.first.sphere if result.first else None),
                      (None, 0, None) if tied else ("1a", 1, 5))
                table.write(f"{shape}\t{formula}\t{side}\t{i}\t{j}\t{result.rule or '-'}\t"
                            f"{result.sign}\t{result.first.sphere if result.first else '-'}\n")
    return inputs, rd, sites


def run(shape, jar, sort_source, out):
    out.mkdir(parents=True, exist_ok=True)
    inputs, rd, sites = prepare(shape, out)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        stock, candidate = classpaths(work, jar, sort_source)
        records, titles = structure_input(inputs, work)
        for policy, cp in (("stock", stock), ("candidate", candidate)):
            values = dict(java_labels(work, cp, records, titles))
            check(list(values), list(rd))
            with (out / f"{policy}.tsv").open("w") as table:
                table.write("model\tvector\n")
                table.writelines(f"{key}\t{value}\n" for key, value in values.items())
        probes(work, inputs, sites, stock, candidate, out)


def probes(work, inputs, sites, stock, candidate, out):
    paths = [",".join(str(sites[tag + side]) for tag in (41, 31, 21, 61, 11)) for side in (0, 1)]
    java("-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", stock,
         "-d", work, HERE / "LateIsotopeTrace.java", HERE / "UnmarkedForkRows.java")
    for policy, cp in (("stock", stock), ("candidate", candidate)):
        path = os.pathsep.join((str(work), cp))
        # In candidate mode the overlay in cp precedes the release jar.
        live = run_java(work, "-cp", path, "com.simolecule.centres.UnmarkedForkRows", inputs,
                        sites[51], *paths, "--with-parents")
        (out / f"{policy}-live.tsv").write_text(live)
        query = ":".join(str(sites[tag]) for tag in (51, 41, 42))
        tracing = subprocess.run(["java", "-Xmx256m", "-cp", path, "com.simolecule.centres.LateIsotopeTrace",
                                  str(inputs)], text=True, input=(query + "\n") * len(CASES),
                                 check=True, capture_output=True, env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"})
        (out / f"{policy}-prefixes.tsv").write_text(tracing.stdout)


def grouped_row(tails, row):
    blocks = [[value for tail, value in zip(tails, row, strict=True) if tail == group]
              for group in dict.fromkeys(tails)]
    return tuple(v for block in blocks for v in sorted(block, reverse=True))


def fork_class(tails, row):
    # Each rank chooses one signature, including its subbranch configurations.
    # Repeated (tail, signature) makes two physical children exchangeable.
    return 2 if len(set(zip(tails, row, strict=True))) == 3 else 0


def sign(left, right):
    return (left > right) - (left < right)


def vector_table(file):
    with file.open() as table:
        rows = list(csv.DictReader(table, delimiter="\t"))
    check([r["model"] for r in rows], [name(*p) for p in CASES])
    return [r["vector"].split() for r in rows]


def interpret(shape, policy, sites, index, rows, live, prefix, vector):
    key, descriptor, *obs = live.split("\t")
    check((key, len(obs)), (name(*rows), 10))
    rec, focus, left, right, traced, values = prefix.split("\t")
    check(tuple(map(int, (rec, focus, left, right))), (index, sites[51], sites[41], sites[42]))
    check(traced, descriptor)
    signed = tuple(map(int, values.split(",")))
    check(signed[:4], (0,) * 4)
    check(signed[:-1], (0,) * (len(signed) - 1))
    if len(signed) == 8:
        check((key, descriptor, signed[-1]), ("111_111", "seqCis", 2))
    else:
        check(len(signed) in (5, 6), True)
        check(descriptor, {-1: "E", 1: "Z"}[signed[-1]])
    endpoints = "z" if descriptor == "seqCis" else descriptor
    check(vector[:2], [f"{sites[tag] + 1}{endpoints}" for tag in (50, 51)])
    tails = SHAPES[shape]
    parents, children, parent_aux = [], [], []
    assigned = {int(match[1]) - 1: match[2] for match in
                (re.fullmatch(r"(\d+)([RSrsEZez])", token) for token in vector)}
    for side, row in enumerate(rows):
        raw, shallow, complete = obs[3 * side:3 * side + 3]
        carrier, parent = obs[6 + 2 * side:8 + 2 * side]
        check(carrier, ("R", "S")[side])
        check(tuple(CLASSES[v] for v in raw.split(",")), row)
        check(CLASSES[parent], fork_class(tails, row))
        # The parent hand reverses on rerooting; child and carrier descriptors agree.
        check(assigned.get(sites[31 + side]), {"Unknown": None, "R": "S", "S": "R"}[parent])
        check(assigned[sites[41 + side]], carrier)
        for (tag, _), child_aux in zip(CHILDREN, raw.split(","), strict=True):
            check(assigned.get(sites[tag + side], "Unknown"), child_aux)
        mapped = {sites[tag + side]: v for (tag, _), v in zip(CHILDREN, row, strict=True)}
        block = grouped_row(tails, row)
        shallow_key = tuple(sorted(row, reverse=True)) if policy == "stock" else block
        for order, expected in ((shallow, shallow_key), (complete, block)):
            indices = [int(x) for x in order.split(",")]
            check(sorted(indices), sorted(mapped))
            check(tuple(mapped[i] for i in indices), expected)
        parents.append(CLASSES[parent])
        children.append((shallow_key, block))
        parent_aux.append(parent)
    child = sign(*children)
    parent = sign(*parents)
    predicted = parent or child
    check(signed[4], predicted)
    return descriptor, parent_aux, parent, child, values, len(signed)


def verify(shape, out, reports):
    sites = mapped_sites(shape)
    with (out / "all.smi").open() as structures:
        for (left, right), line in zip(CASES, structures, strict=True):
            smi = re.sub(r":\d+(?=\])", "", model(SHAPES[shape], left, right))
            check(line.rstrip("\n"), f"{smi}\t{name(left, right)}")
    rd = vector_table(out / "rd.tsv")
    data = {}
    for policy in ("stock", "candidate"):
        data[policy] = tuple(zip(vector_table(out / f"{policy}.tsv"),
                                 (out / f"{policy}-live.tsv").read_text().splitlines(),
                                 (out / f"{policy}-prefixes.tsv").read_text().splitlines(), strict=True))
    counts = Counter()
    with (reports / "census.tsv").open("w") as table:
        writer = csv.writer(table, delimiter="\t", lineterminator="\n")
        writer.writerow(("model", "left_fork_aux", "right_fork_aux", "fork_sign",
                         "stock_child_sign", "candidate_child_sign", "stock_prefix",
                         "candidate_prefix", "stock_descriptor", "candidate_descriptor"))
        for i, (rows, reference, stock, candidate) in enumerate(zip(CASES, rd, *data.values(), strict=True)):
            check(stock[0], reference)
            check(stock[0][2:], candidate[0][2:])
            before, after = [interpret(shape, policy, sites, i, rows, live, trace, vec)
                             for policy, (vec, live, trace) in (("stock", stock), ("candidate", candidate))]
            s, auxiliaries, fork, c1, p1, n1 = before
            t, other, fork2, c2, p2, n2 = after
            check((auxiliaries, fork, n1), (other, fork2, n2))
            changed = s != t
            check(changed, not fork and c1 * c2 < 0)
            counts["different_forks"] += bool(fork)
            counts["opposite_child_signs"] += c1 * c2 < 0
            counts["changed"] += changed
            counts["rule4b"] += n1 == 6
            counts["rule5"] += n1 == 8
            counts["stock_child_only_wrong"] += c1 != int(p1.split(",")[4])
            counts["candidate_child_only_wrong"] += c2 != int(p2.split(",")[4])
            writer.writerow((name(*rows), *auxiliaries, fork, c1, c2, p1, p2, s, t))
    check(tuple(counts[k] for k in ("different_forks", "opposite_child_signs", "changed",
                                    "rule4b", "rule5")), EXPECTED[shape])
    with (reports / "summary.tsv").open("w") as table:
        writer = csv.writer(table, delimiter="\t", lineterminator="\n")
        writer.writerow(("shape", "formula", "encodings", *counts))
        writer.writerow((shape, FORMULAS[shape], len(CASES), *counts.values()))
    print(f"{shape} {FORMULAS[shape]}: {len(CASES)} encodings, {counts['changed']} E/Z changes, "
          f"{counts['rule4b']} Rule 4b decisions, {counts['rule5']} Rule 5 decision.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--centres", type=Path)
    cli.add_argument("--sort-source", type=Path)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--shape", choices=SHAPES)
    cli.add_argument("--verify-existing", action="store_true",
                     help="recheck previously collected reader vectors, local auxiliaries and traces")
    args = cli.parse_args()
    if not args.verify_existing and (not args.centres or not args.sort_source):
        cli.error("--centres and --sort-source are required when collecting assignments")
    check(rdBase.rdkitVersion, "2025.09.6")
    for shape in ((args.shape,) if args.shape else SHAPES):
        output = (args.out / shape).resolve()
        if args.verify_existing:
            with TemporaryDirectory() as directory:
                reports = Path(directory)
                prepare(shape, reports)
                verify(shape, output, reports)
                for filename in ("all.smi", "rd.tsv", "constitution.tsv", "census.tsv", "summary.tsv"):
                    if not cmp(reports / filename, output / filename, shallow=False):
                        raise ValueError(f"Regenerated report differs from {output / filename}")
        else:
            run(shape, args.centres, args.sort_source, output)
            verify(shape, output, output)
