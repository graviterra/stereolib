"""Seeded differential screen of neutral explicit-H carbon rings.

prepare builds the graphs and Cartesian inputs, and obtains Jmol's
atom and double-bond assignments on the original and X-reflected geometries. Run
RandomRingReplay.lean on cases.jsonl under the repository's bounded verification
procedure, then use compare. A public '?' (undetermined) differs from a
completed '-' (no tetrahedral label). Atom IDs in the exchange files are zero-based.
"""

import argparse
import hashlib
import json
import random
import re
import subprocess
from collections import Counter
from pathlib import Path

from check_figure14_regeneration import LAUNCHER, pinned_jmol_inputs

FAMILIES = ("monocycle", "spiro", "fused", "exocyclic")
ATOM_LABELS = set("RSrs-")
BOND_LABELS = set("EZez-")


def build_graph(family, rng, wide=False, branched=False, stereogenic=False, nested_marks=False, twin_marks=False):
    from rdkit import Chem

    mol = Chem.RWMol()

    def atom(symbol="C"):
        return mol.AddAtom(Chem.Atom(symbol))

    def join(a, b, double=False):
        mol.AddBond(a, b, Chem.BondType.DOUBLE if double else Chem.BondType.SINGLE)

    def chain(start, length):
        for _ in range(length):
            end = atom()
            join(start, end)
            start = end
        return start

    def ring(first, size):
        vertices = [first] + [atom() for _ in range(size - 1)]
        for a, b in zip(vertices, vertices[1:] + vertices[:1]):
            join(a, b)
        return vertices

    def pendant(start, size, limit):
        if twin_marks:
            fork = chain(start, rng.randrange(size // 2 + 2) + 1)
            spacer = rng.randrange(4)
            lo, hi = sorted(rng.sample(range(1, 5), 2))
            for _ in range(2):
                mark = chain(fork, spacer + 1)
                chain(mark, lo)
                chain(mark, hi)
            return fork
        if nested_marks and rng.randrange(5) != 0:
            fork = chain(start, rng.randrange(size // 2 + 2) + 1)
            chain(fork, 1)
            if rng.choice((True, False)):
                chain(fork, 2)
            distal = chain(fork, 1)
            chain(distal, 1)
            chain(distal, rng.randint(2, 4))
            return fork
        if stereogenic and rng.randrange(4) != 0:
            fork = chain(start, rng.randrange(size // 2 + 2) + 1)
            a, b = rng.sample(range(1, 5), 2)
            chain(fork, a)
            chain(fork, b)
            return fork
        if not branched:
            return chain(start, rng.randint(1, limit))
        # Place the first branch before, at or after the alkene carbon's sphere.
        prefix = rng.randrange(size // 2 + 2)
        fork = chain(start, prefix + 1)
        arms = rng.choice((2, 3))
        length = rng.randint(1, 3)
        nested = rng.randrange(5) == 0
        for _ in range(arms):
            tip = chain(fork, length)
            if nested:
                chain(tip, 1)
                chain(tip, 1)
        return fork

    if family == "exocyclic":
        sizes = tuple(range(4, 15, 2)) if wide else (4, 6, 8)
        limit = 8 if wide else 4
        size = rng.choice(sizes)
        cycle = ring(atom(), size)
        center = cycle[size // 2]
        pendant(center, size, limit)
        partner = atom()
        join(cycle[0], partner, True)
        if twin_marks or rng.choice((True, False)):
            chain(partner, rng.randint(1, limit))
        else:
            size2 = rng.choice(sizes if wide else (4, 6))
            ring2 = ring(partner, size2)
            pendant(ring2[size2 // 2], size2, limit if wide else 3)
    else:
        cycle = ring(atom(), rng.randint(3, 6) if family == "monocycle" else rng.randint(3, 4))
        if family == "spiro":
            ring(cycle[0], rng.randint(3, 4))
        elif family == "fused":
            join(chain(cycle[0], rng.randint(1, 2)), cycle[1])
        available = [a.GetIdx() for a in mol.GetAtoms() if a.GetDegree() < 4]
        for i in rng.sample(available, rng.randint(1, min(3, len(available)))):
            join(i, atom(rng.choice(("C", "F", "O"))))
    graph = mol.GetMol()
    Chem.SanitizeMol(graph)
    return graph


def sample(family, seed, index, wide=False, relax=False, branched=False, smiles_input=None,
           stereogenic=False, nested_marks=False, twin_marks=False):
    from rdkit import Chem
    from rdkit.Chem import AllChem

    rng = random.Random(seed)
    if smiles_input is None:
        graph = build_graph(family, rng, wide, branched, stereogenic, nested_marks, twin_marks)
    else:
        graph = Chem.MolFromSmiles(smiles_input)
    if graph is None:
        raise ValueError(f"invalid molecular input {smiles_input!r}")
    smiles = Chem.MolToSmiles(graph)
    mol = Chem.AddHs(graph)
    order = list(range(mol.GetNumAtoms()))
    rng.shuffle(order)
    mol = Chem.RenumberAtoms(mol, order)
    params = AllChem.ETKDGv3()
    params.randomSeed = rng.randrange(1, 2**31-1)
    params.numThreads = 1
    if AllChem.EmbedMolecule(mol, params) != 0:
        return None, smiles
    if relax and AllChem.MMFFOptimizeMolecule(mol, maxIters=1000) != 0:
        raise ValueError(f"MMFF94 relaxation did not converge for {family}, seed {seed}")
    points = [[round(10000 * x) for x in p] for p in mol.GetConformer().GetPositions()]
    atoms = [a.GetSymbol() for a in mol.GetAtoms()]
    bonds = [[b.GetBeginAtomIdx(), b.GetEndAtomIdx(), int(b.GetBondTypeAsDouble())]
             for b in mol.GetBonds()]
    roots, methylenes = [], []
    for a in mol.GetAtoms():
        if a.GetSymbol() == "C" and a.GetDegree() == 4:
            h = sum(n.GetSymbol() == "H" for n in a.GetNeighbors())
            if h <= 1:
                roots.append(a.GetIdx())
            elif h == 2:
                methylenes.append(a.GetIdx())
    if methylenes:
        roots.append(rng.choice(methylenes))
    return dict(name=f"{family}-{index:03d}", atoms=atoms, bonds=bonds,
                points=points, roots=roots, seed=seed, smiles=smiles), smiles


def molfile(case, mirror):
    lines = [case["name"], "  TetraStereo".ljust(20) + "3D", "",
             f'{len(case["atoms"]):3}{len(case["bonds"]):3}  0  0  0  0            999 V2000']
    for (x, y, z), symbol in zip(case["points"], case["atoms"], strict=True):
        xyz = (-x if mirror else x, y, z)
        lines.append("".join(f"{v/10000:10.4f}" for v in xyz) + f" {symbol:<3} 0  0")
    lines.extend(f"{a+1:3}{b+1:3}{k:3}  0" for a, b, k in case["bonds"])
    return "\n".join([*lines, "M  END", ""])


def sites(case):
    if any(order == 2 for _, _, order in case["bonds"]):
        return [*case["roots"], "bond"]
    return case["roots"]


def validate_reference_cases(cases):
    """Reject unsafe interpolation and unsupported multiple-alkene reference inputs."""
    if not cases:
        raise ValueError("expected a nonempty saved corpus")
    names = set()
    for c in cases:
        name = c.get("name")
        if not isinstance(name, str) or re.fullmatch(r"[A-Za-z0-9_-]+", name) is None or name in names:
            raise ValueError("case names must be unique ASCII identifiers")
        names.add(name)
        atoms, points, bonds, roots = (c.get(k) for k in ("atoms", "points", "bonds", "roots"))
        if not isinstance(atoms, list) or not atoms or any(a not in ("C", "H") for a in atoms):
            raise ValueError(f"{name}: expected explicit hydrocarbon atoms")
        if not isinstance(points, list) or len(points) != len(atoms) or any(
            not isinstance(p, list) or len(p) != 3 or any(type(v) is not int for v in p) for p in points
        ):
            raise ValueError(f"{name}: expected one integer Cartesian triple per atom")
        if not isinstance(roots, list) or any(type(i) is not int or not 0 <= i < len(atoms) for i in roots) or len(set(roots)) != len(roots):
            raise ValueError(f"{name}: expected unique integer root IDs")
        if not isinstance(bonds, list) or any(
            not isinstance(b, list) or len(b) != 3 or any(type(v) is not int for v in b)
            or not (0 <= b[0] < len(atoms) and 0 <= b[1] < len(atoms)) or b[0] == b[1]
            or b[2] not in (1, 2) for b in bonds
        ):
            raise ValueError(f"{name}: invalid bond records")
        if sum(b[2] == 2 for b in bonds) > 1:
            raise ValueError(f"{name}: reference replay supports at most one double bond; diene controls are public scope checks only")


def reference(cases, directory):
    validate_reference_cases(cases)
    directory = directory.resolve()
    jar, _ = pinned_jmol_inputs(directory)
    launcher = directory / LAUNCHER
    commands, expected = [], set()
    for c in cases:
        for view in ("original", "mirror"):
            file = directory / f"{c['name']}-{view}.mol"
            file.write_text(molfile(c, view == "mirror"))
            commands += [f'load "{file.name}"', "set cipRule6Full false", "calculate chirality"]
            for root in c["roots"]:
                key = (c["name"], root, view)
                expected.add(key)
                commands.append(f'print "RESULT {key[0]} {root} {view} [" + {{atomno={root+1}}}.chirality + "]"')
            for a, b, order in c["bonds"]:
                if order == 2:
                    expected.add((c["name"], "bond", view))
                    commands.append(f'print "RESULT {c["name"]} bond {view} [" + '
                                    f'{{atomno={a+1}}}.chirality + "," + {{atomno={b+1}}}.chirality + "]"')
    script = directory / "reference.spt"
    script.write_text("\n".join([*commands, 'print "RING_SCREEN_COMPLETE"', ""]))
    result = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                             str(launcher.resolve()), "-nos", str(script.resolve())],
                            cwd=directory, text=True, capture_output=True, check=True, timeout=600)
    log = result.stdout + result.stderr
    (directory / "jmol.log").write_text(log)
    if log.splitlines().count("RING_SCREEN_COMPLETE") != 1 or "script ERROR" in log:
        raise ValueError("incomplete Jmol run; see jmol.log")
    rows = {}
    for line in log.splitlines():
        if line.startswith("RESULT "):
            hit = re.fullmatch(r"RESULT ([\w-]+) (\d+|bond) (original|mirror) \[([A-Za-z,]*)\]", line)
            if not hit:
                raise ValueError(line)
            if hit[2] == "bond":
                left, right = hit[4].split(",")
                if left != right or (left or "-") not in BOND_LABELS:
                    raise ValueError(line)
                key = hit[1], "bond", hit[3]
                label = left or "-"
            else:
                key = hit[1], int(hit[2]), hit[3]
                label = hit[4] or "-"
                if label not in ATOM_LABELS:
                    raise ValueError(line)
            if key in rows:
                raise ValueError(f"duplicate {key}")
            rows[key] = label
    if rows.keys() != expected:
        raise ValueError("missing or unexpected reference rows")
    return rows


def prepare(args):
    import rdkit

    directory = args.directory
    rng = random.Random(args.seed)
    cases, skipped = [], []
    families = (args.family,) if args.family else FAMILIES
    generated_exocyclic = any((args.wide, args.branched, args.stereogenic, args.nested_marks, args.twin_marks))
    if generated_exocyclic and families != ("exocyclic",):
        raise ValueError("the exocyclic options require --family exocyclic")
    if args.case_seed and (len(families) != 1 or args.per_family != 1):
        raise ValueError("--case-seed requires a single family and --per-family 1")
    inputs = None
    if args.structures:
        if families != ("exocyclic",) or generated_exocyclic or args.case_seed:
            raise ValueError("--structures takes an explicit exocyclic series with consecutive case seeds")
        inputs = [line.strip() for line in args.structures.read_text().splitlines() if line.strip()]
        if not inputs:
            raise ValueError("empty structure series")
    count = len(inputs) if inputs else args.per_family
    directory.mkdir(parents=True, exist_ok=False)
    for i in range(count):
        for family in families:
            if inputs:
                seed = args.seed + i
            elif args.case_seed:
                seed = args.seed
            else:
                seed = rng.getrandbits(32)
            case, smiles = sample(
                family, seed, i, wide=args.wide, relax=args.relax, branched=args.branched,
                smiles_input=inputs[i] if inputs else None, stereogenic=args.stereogenic,
                nested_marks=args.nested_marks, twin_marks=args.twin_marks)
            if case is None:
                skipped.append(dict(seed=seed, family=family, smiles=smiles))
            else:
                cases.append(case)
    (directory / "cases.jsonl").write_text("".join(json.dumps(c)+"\n" for c in cases))
    metadata = dict(seed=args.seed, per_family=count, rdkit=rdkit.__version__, skipped=skipped,
                    families=families, wide=args.wide, branched=args.branched,
                    stereogenic=args.stereogenic, nested_marks=args.nested_marks, twin_marks=args.twin_marks,
                    case_seed=args.case_seed, relax=args.relax,
                    supplied_smiles=inputs, cases_sha256=hashlib.sha256((directory / "cases.jsonl").read_bytes()).hexdigest())
    (directory / "metadata.json").write_text(json.dumps(metadata, indent=2)+"\n")
    if not cases:
        raise ValueError("no successful embeddings; see metadata.json")
    rows = reference(cases, directory)
    (directory / "reference.tsv").write_text("".join(
        f"{c['name']} {i} {rows[c['name'], i, 'original']} {rows[c['name'], i, 'mirror']}\n"
        for c in cases for i in sites(c)))
    print(f"{len(cases)} graphs, {len(skipped)} embedding failures, {len(rows)} reference readings")


def read_rows(path, public=False):
    data = {}
    for line in path.read_text().splitlines():
        name, atom, original, mirror = line.split()
        key = name, "bond" if atom == "bond" else int(atom)
        labels = (BOND_LABELS if atom == "bond" else ATOM_LABELS) | ({"?"} if public else set())
        if key in data or original not in labels or mirror not in labels:
            raise ValueError(f"invalid row: {line}")
        data[key] = original, mirror
    return data


def compare(args):
    inputs = (args.directory / "cases.jsonl").read_bytes()
    metadata_path = args.directory / "metadata.json"
    if metadata_path.exists():
        metadata = json.loads(metadata_path.read_text())
        if hashlib.sha256(inputs).hexdigest() != metadata["cases_sha256"]:
            raise ValueError("case hash differs from metadata")
    cases = [json.loads(line) for line in inputs.splitlines()]
    if not cases or len({c["name"] for c in cases}) != len(cases):
        raise ValueError("missing cases or duplicate case names")
    expected = {(c["name"], i) for c in cases for i in sites(c)}
    ref = read_rows(args.directory / "reference.tsv")
    actual = read_rows(args.result, public=True)
    if ref.keys() != expected or actual.keys() != expected:
        raise ValueError(f"incomplete or unexpected rows: reference {len(ref)}, actual {len(actual)}, expected {len(expected)}")
    counts = Counter()
    mismatches = []
    for case in cases:
        for i in sites(case):
            key = case["name"], i
            status = "match" if actual[key] == ref[key] else "undetermined" if "?" in actual[key] else "disagree"
            family = key[0].split("-")[0] if i != "bond" else "double bond"
            counts[family, status] += 1
            if status != "match":
                mismatches.append(dict(name=key[0], root=i, seed=case.get("seed"), smiles=case.get("smiles"),
                                       public=actual[key], reference=ref[key]))
    for f in sorted({family for family, _ in counts}):
        print(f"{f}: " + ", ".join(f"{counts[f,k]} {k}" for k in ("match","undetermined","disagree")))
    print(json.dumps(mismatches, indent=2))
    return bool(mismatches)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    prep = sub.add_parser("prepare")
    prep.add_argument("directory", type=Path)
    prep.add_argument("--seed", type=int, required=True)
    prep.add_argument("--family", choices=FAMILIES, help="generate only this topology")
    prep.add_argument("--structures", type=Path, help="one exocyclic SMILES per line, starting with the given case seed")
    prep.add_argument("--twin-marks", action="store_true", help="two constitutionally identical stereogenic secondary alkyl twigs")
    prep.add_argument("--nested-marks", action="store_true", help="include pendants with a second stereogenic carbon beyond the first")
    prep.add_argument("--stereogenic", action="store_true", help="include single stereogenic methines with unequal linear arms")
    prep.add_argument("--branched", action="store_true", help="generate constitutionally symmetric branched alkyl tails")
    prep.add_argument("--wide", action="store_true", help="use even rings through size 14 and tails through length 8")
    prep.add_argument("--relax", action="store_true", help="relax the generated embedding with MMFF94 before rounding")
    prep.add_argument("--case-seed", action="store_true", help="replay the seed printed for a single case")
    prep.add_argument("--per-family", type=int, default=8, choices=range(1, 257), metavar="1..256")
    comp = sub.add_parser("compare")
    comp.add_argument("directory", type=Path)
    comp.add_argument("result", type=Path)
    replay = sub.add_parser("reference", help="read saved JSONL with pinned Jmol; no RDKit needed")
    replay.add_argument("cases", type=Path)
    replay.add_argument("directory", type=Path, help="fresh output directory")
    args = parser.parse_args()
    if args.command == "prepare":
        prepare(args)
    elif args.command == "reference":
        cases = [json.loads(line) for line in args.cases.read_text().splitlines() if line.strip()]
        validate_reference_cases(cases)
        args.directory.mkdir(parents=True, exist_ok=False)
        rows = reference(cases, args.directory)
        (args.directory / "reference.tsv").write_text("".join(
            f"{c['name']} {i} {rows[c['name'], i, 'original']} {rows[c['name'], i, 'mirror']}\n"
            for c in cases for i in sites(c)))
    else:
        raise SystemExit(compare(args))
