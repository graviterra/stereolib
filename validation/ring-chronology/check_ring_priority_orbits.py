"""Check fork-hand orbits and the three-child predictor against molecular readers.

For each constitutional partition enumerate 54 x 54 atom-ordered input diagrams.
Test both directions of equality between orbit keys and RDKit canonical isomeric
SMILES. For one representative per orbit, compare all assignments from the stock
and inherited Centres sorts and the actual signed primary comparison with the
predictor. This panel fixes the alkene face and the surrounding donor frames.
"""
import argparse
import csv
import os
import re
import subprocess
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from filecmp import cmp
from itertools import combinations, product
from pathlib import Path
from tempfile import TemporaryDirectory

from rdkit import Chem, rdBase

from check_hanson_duplicate_history import check, java
from check_late_isotope_transfer import encode, labels
from check_three_child_class_census import CHILDREN, ROWS, drawing
from centres_rule4a_inheritance import classpaths
from three_child_ring_priority import arm, descriptor

TAILS = {
    "strict": ("C1CC1", "CCC", "CC"), "top": ("C1CC1", "C1CC1", "CC"),
    "bottom": ("C1CC1", "CC", "CC"), "all": ("CC", "CC", "CC"),
}
COUNTS = {"strict": 2916, "top": 729, "bottom": 729, "all": 121}
STATES = tuple(product(ROWS, (0, 1)))
BATCH = 200
POLICIES = ("stock", "inherited")
PUBLIC = {"E": "E", "Z": "Z", "seqCis": "z"}
LAST = {"4a": 4, "4b": 5, "5": 7}
HERE = Path(__file__).resolve().parent


def orbit_key(state, tails):
    """Increasing class order within each tied block; exchange reverses the hand."""
    row, hand = state
    letters = []
    repeated = False
    for tail in dict.fromkeys(tails):
        block = [rank for rank, t in zip(row, tails, strict=True) if t == tail]
        letters.extend(map(str, sorted(block)))
        hand ^= sum(a > b for a, b in combinations(block, 2)) % 2
        repeated |= len(set(block)) != len(block)
    return "".join(letters) + ("x" if repeated else str(hand))


def molecular_inputs(shape, out):
    tails = TAILS[shape]
    children = tuple((tag, tail) for (tag, _), tail in zip(CHILDREN, tails, strict=True))
    codes = {state: orbit_key(state, tails) for state in STATES}
    refs = {}
    for state, code in codes.items():
        first = refs.setdefault(code, state)
        check(arm(shape, *first), arm(shape, *state))
    tags = drawing(ROWS[0], ROWS[0], children=children)
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in Chem.MolFromSmiles(tags).GetAtoms()
             if a.GetAtomMapNum()}
    by_key, by_smiles, chosen = {}, {}, {}
    with (out / "orbits.tsv").open("w") as audit:
        print("left_row\tleft_hand\tright_row\tright_hand\torbit\tcanonical_isomeric_smiles", file=audit)
        for left, right in product(STATES, repeat=2):
            lc, rc = codes[left], codes[right]
            name = f"{lc}_{rc}"
            (lrow, lh), (rrow, rh) = left, right
            raw = drawing(lrow, rrow, children=children, fork_hands=("@" * (lh + 1), "@" * (rh + 1)))
            smi = re.sub(r":\d+(?=\])", "", raw)
            mol = Chem.MolFromSmiles(smi)
            canonical = Chem.MolToSmiles(mol, isomericSmiles=True)
            check(by_key.setdefault(name, canonical), canonical)
            check(by_smiles.setdefault(canonical, name), name)
            print("".join(map(str, lrow)), lh, "".join(map(str, rrow)), rh, name,
                  canonical, sep="\t", file=audit)
            if (left, right) == (refs[lc], refs[rc]):
                chosen[name] = (smi, labels(mol), arm(shape, *left), arm(shape, *right))
    check((len(by_key), len(by_smiles), len(chosen)), (COUNTS[shape],) * 3)
    return dict(sorted(chosen.items())), sites


def run_batch(job):
    path, output, nrecords, cp, kind, query = job
    cls = "LateIsotopeTrace" if kind == "traces" else "LabelCip"
    command = ["java", "-Xmx256m", "-cp", cp, "com.simolecule.centres." + cls, str(path)]
    data = (query + "\n") * nrecords if kind == "traces" else ""
    proc = subprocess.run(command, input=data, text=True, capture_output=True, timeout=300,
                          env={"PATH": os.environ["PATH"], "LANG": "C.UTF-8"})
    if proc.returncode:
        raise ValueError(f"{path.name} {cls} failed: {proc.stderr}")
    check(len(proc.stdout.splitlines()), nrecords)
    output.write_text(proc.stdout)


def batch_path(out, start, suffix):
    return out / f"batch-{start:04}.{suffix}"


def prepare_batches(chosen, sites, out, reports, workers, class_paths):
    keys = list(chosen)
    query = ":".join(str(sites[tag]) for tag in (51, 41, 42))
    jobs = []
    with (reports / "representatives.smi").open("w") as panel:
        for start in range(0, len(keys), BATCH):
            batch = keys[start:start+BATCH]
            data = "".join(f"{chosen[k][0]}\t{k}\n" for k in batch)
            panel.write(data)
            path = batch_path(out, start, "smi")
            if class_paths is None:
                check(path.read_text(), data)
                continue
            path.write_text(data)
            for policy, cp in zip(POLICIES, class_paths, strict=True):
                for kind in ("vectors", "traces"):
                    jobs.append((path, batch_path(out, start, policy + "." + kind),
                                 len(batch), cp, kind, query))
    if jobs:
        with ThreadPoolExecutor(max_workers=workers) as pool:
            list(pool.map(run_batch, jobs))


def confirm(shape, chosen, sites, out, reports):
    names = list(chosen)
    counts = Counter()
    fields = ("descriptor", "rule", "signed_prefix", "full_vector")
    with (reports / "comparisons.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["model", "left_fork_aux", "right_fork_aux", "rdkit_full_vector",
                         *(f"{p}_{f}" for p in POLICIES for f in fields)])
        for start in range(0, len(names), BATCH):
            batch = names[start:start+BATCH]
            observed = {}
            for policy in POLICIES:
                for kind in ("vectors", "traces"):
                    rows = batch_path(out, start, policy + "." + kind).read_text().splitlines()
                    check(len(rows), len(batch))
                    observed[policy, kind] = rows
            for i, name in enumerate(batch):
                _, rd, left, right = chosen[name]
                row = [name, left.fork, right.fork, encode(rd)]
                predictions = []
                for policy in POLICIES:
                    desc, rule = descriptor(left, right, policy)
                    codes, title = observed[policy, "vectors"][i].split("\t")
                    check(title, name)
                    expected = dict(rd)
                    for tag in (50, 51):
                        expected[sites[tag]] = PUBLIC[desc]
                    if policy == "stock":
                        check(rd, expected)
                    check(codes, encode(expected))
                    *ids, internal, prefix = observed[policy, "traces"][i].split("\t")
                    check(tuple(map(int, ids)), (i, sites[51], sites[41], sites[42]))
                    check(internal, desc)
                    sign = {"E": -1, "Z": 1, "seqCis": 2}[desc]
                    check(list(map(int, prefix.split(","))), [0] * LAST[rule] + [sign])
                    counts[policy, rule] += 1
                    predictions.append(desc)
                    row.extend((desc, rule, prefix, codes))
                counts["changes"] += predictions[0] != predictions[1]
                writer.writerow(row)
    print(f"{shape}: {len(STATES)**2} raw diagrams; {len(names)} canonical pairs; "
          f"{counts['changes']} endpoint differences; "
          f"stock rules {dict((r, counts['stock',r]) for r in LAST)}; "
          f"inherited rules {dict((r, counts['inherited',r]) for r in LAST)}.", flush=True)


def main(args):
    check(rdBase.rdkitVersion, "2025.09.6")
    with TemporaryDirectory() as d:
        work = Path(d)
        cps = None
        if not args.verify_existing:
            stock, inherited = classpaths(work, args.centres, args.sort_source)
            java("-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", stock,
                 "-d", work, HERE / "LateIsotopeTrace.java")
            cps = [os.pathsep.join((str(work), cp)) for cp in (stock, inherited)]
        for shape in ([args.shape] if args.shape else TAILS):
            out = (args.out / shape).resolve()
            reports = work / shape if args.verify_existing else out
            reports.mkdir(parents=True, exist_ok=True)
            chosen, sites = molecular_inputs(shape, reports)
            prepare_batches(chosen, sites, out, reports, args.jobs, cps)
            confirm(shape, chosen, sites, out, reports)
            if args.verify_existing:
                for name in ("orbits.tsv", "representatives.smi", "comparisons.tsv"):
                    if not cmp(reports / name, out / name, shallow=False):
                        raise ValueError(f"Regenerated report differs from {out / name}")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--out", type=Path, required=True)
    cli.add_argument("--shape", choices=TAILS)
    cli.add_argument("--jobs", type=int, default=4, choices=range(1, 13))
    cli.add_argument("--centres", type=Path)
    cli.add_argument("--sort-source", type=Path)
    cli.add_argument("--verify-existing", action="store_true",
                     help="Regenerate and check every orbit and RDKit vector against saved Java batches.")
    args = cli.parse_args()
    if not args.verify_existing and (args.centres is None or args.sort_source is None):
        cli.error("Provide --centres and --sort-source to collect reader output")
    main(args)
