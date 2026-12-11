"""Read a nine-membered alkene with two returning cyclohexyl substituents.

Each arm is encoded by the four SMILES frame bits (Q,A,J,B) around Q-A-U-J-V-B-Q,
where J is a single physical CH(Me) junction reached through both A and B.
The two routes at Q are constitutionally equal. All reported atom IDs are zero-based
except for the complete descriptor vectors, which use the Centres one-based format.
"""
import argparse
import csv
import os
import re
import subprocess
from collections import Counter, defaultdict
from hashlib import sha256
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula

from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import check
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table, bond_table
from check_late_isotope_transfer import compare_carriers, drawing as parent_drawing, encode, labels
from check_three_child_ring import component, embedded, place, refined
from check_unmarked_rule4a_rings import PARENT_HASH
from centres_rule4a_inheritance import classpaths, labels as centres_labels, run_java, structure_input
from refine_endocyclic_rule4a_coordinates import alkene_torsions, coordinate_block, geometry_passes

HERE = Path(__file__).resolve().parent
WORDS = tuple("".join(x) for x in product("01", repeat=4))
CANONICAL = tuple(w for w in WORDS if w.startswith("0"))
STAGES = ("1a", "1b", "2", "3", "4a", "4b", "4c", "5")
COUNTS = {"4a": 32, "4b": 20, "4c": 4, "5": 8}


def substituent(side, word, spacing=1):
    q, a, z, b = ("@@" if bit == "1" else "@" for bit in word)
    chain = "C" * spacing
    return (f"[C{q}:{31+side}]1(C)[C{a}H:{21+side}](C){chain}"
            f"[C{z}H:{61+side}](C){chain}[C{b}H:{11+side}]1C")


def unmapped(drawing):
    return re.sub(r":\d+(?=\])", "", drawing)


def molecule(left, right, spacing=1):
    src = (f"C7/[CH:50]=[C:51]8\\[C@H:41]({substituent(0, left, spacing)})CCCC"
           f"[C@H:43]7CCCC[C@@H:42]8{substituent(1, right, spacing)}")
    tagged = Chem.MolFromSmiles(src)
    sites = {a.GetAtomMapNum(): a.GetIdx() for a in tagged.GetAtoms() if a.GetAtomMapNum()}
    smiles = unmapped(src)
    mol = Chem.MolFromSmiles(smiles)
    mol.SetProp("_Name", f"{left}-{right}")
    return smiles, mol, sites


def arm(word, carrier):
    q, a, z, b = map(int, word)
    hand = ("R", "S")
    if a == b:
        fork = "R" if q ^ a ^ z else "S"
        pair = (fork == carrier, hand[a] == carrier)
        key = (1, pair, 0)
    else:
        fork = "r" if q ^ a else "s"
        key = (0, (a == z, False), fork == "r")
    # Read A,J,B on one circuit and B,J,A on the other. The same atom J
    # has opposite occurrence auxiliaries. Both traversals end at a copy of Q.
    occurrences = (carrier, fork, hand[a], hand[z], hand[b], hand[b], hand[1-z], hand[a])
    return key, ",".join(occurrences)


def predict(left, right):
    a, laux = arm(left, "R")
    b, raux = arm(right, "S")
    for rule, lhs, rhs in zip(("4a", "4b", "4c"), a, b, strict=True):
        if lhs != rhs:
            sign = 1 if lhs > rhs else -1
            return ("Z" if sign == 1 else "E", rule, sign, laux, raux)
    return "seqCis", "5", 2, laux, raux


def representative(word):
    q, a, z, b = word
    if q == "0":
        return word
    return "0" + b + str(1-int(z)) + a


def table(path, header, rows):
    with path.open("w", newline="") as stream:
        w = csv.writer(stream, delimiter="\t", lineterminator="\n")
        w.writerow(header)
        w.writerows(rows)


def arm_path(mol, sites, side):
    q, first, join = (sites[t+side] for t in (31, 21, 61))
    ring, = (r for r in mol.GetRingInfo().AtomRings() if q in r and first in r and join in r)
    i = ring.index(q)
    step = 1 if ring[(i+1) % len(ring)] == first else -1
    circuit = [ring[(i + step*j) % len(ring)] for j in range(len(ring))]
    check((circuit[1], circuit[len(ring)//2], circuit[-1]), (first, join, sites[11+side]))
    return [sites[41+side], *circuit]


def constitution(mol, sites, spacing):
    explicit = Chem.AddHs(mol)
    check(CalcMolFormula(explicit), f"C{30 + 4*spacing}H{52 + 8*spacing}")
    check({(a.GetAtomicNum(), a.GetAtomMapNum(), a.GetIsotope()) for a in explicit.GetAtoms()},
          {(6, 0, 0), (1, 0, 0)})
    rings = mol.GetRingInfo().AtomRings()
    check(sorted(len(r) for r in rings if sites[50] in r and sites[51] in r), [9, 9])
    for side in (0, 1):
        ring = arm_path(mol, sites, side)
        check(len(ring) - 1, 4 + 2*spacing)
        check(len(Chem.GetShortestPath(mol, sites[51], sites[61+side])) - 1, spacing + 4)
        result = compare_carriers(explicit, sites[31+side], (sites[21+side], sites[11+side]))
        check((result.rule, result.sign, result.first), (None, 0, None))


def generate(parent_file, sdf):
    """Graft two independently embedded methylated cyclohexanes onto the ring frame."""
    check(sha256(parent_file.read_bytes()).hexdigest(), PARENT_HASH)
    block = blocks(parent_file)["three-classes-ring9-flip0-swap0-C"]
    parent = Chem.RemoveHs(coordinate_mol(block)[0])
    _, old = parent_drawing(9, False, False, True)
    old_xyz = parent.GetConformer().GetPositions()
    core = component(parent, 0, [old[31], old[32]])
    results = []
    for left, right in product(CANONICAL, repeat=2):
        _, mol, sites = molecule(left, right)
        for seed in range(18, 45):
            xyz = np.zeros((mol.GetNumAtoms(), 3))
            keep = component(mol, 0, [sites[31], sites[32]])
            check(len(keep), len(core))
            xyz[keep] = old_xyz[core]
            filled = set(keep)
            for side, word in enumerate((left, right)):
                q, c = sites[31+side], sites[41+side]
                ring = component(mol, q, [c])
                fragment = embedded("CC" + unmapped(substituent(side, word)), seed + side)[1:]
                xyz[ring] = place(fragment, xyz[c], old_xyz[old[31+side]], xyz[sorted(filled-{c})])
                filled.update(ring)
            check(len(filled), len(xyz))
            conf = Chem.Conformer(len(xyz))
            for i, pos in enumerate(xyz):
                conf.SetAtomPosition(i, pos)
            copy = Chem.Mol(mol)
            copy.AddConformer(conf)
            refined_block = refined(Chem.AddHs(copy, addCoords=True))
            if refined_block is not None and labels(coordinate_mol(refined_block)[0]) == labels(mol):
                results.append(refined_block + "$$$$\n")
                break
        else:
            raise ValueError(f"Unable to reconstruct coordinates for {left}-{right}")
    sdf.write_text("".join(results))


def prepare(out):
    census, predictions, rd = [], {}, {}
    canonical = defaultdict(set)
    unique = defaultdict(set)
    with (out / "panel.smi").open("w") as structures:
        for left, right in product(WORDS, repeat=2):
            smiles, mol, sites = molecule(left, right)
            name = mol.GetProp("_Name")
            if not predictions:
                constitution(mol, sites, 1)
            desc, rule, sign, laux, raux = predictions[name] = predict(left, right)
            values = labels(mol)
            code = "z" if desc == "seqCis" else desc
            check((values[sites[50]], values[sites[51]]), (code, code))
            rd[name] = encode(values)
            structures.write(f"{smiles}\t{name}\n")
            reps = (representative(left), representative(right))
            can = Chem.MolToSmiles(mol)
            canonical[reps].add(can)
            unique[can].add(reps)
            census.append((name, *reps, can, desc, rule, sign, laux, raux, rd[name]))
    for partition in (canonical, unique):
        check(len(partition), 64)
        check({len(v) for v in partition.values()}, {1})
    check(dict(Counter(row[5] for row in census)), {k: 4*v for k,v in COUNTS.items()})
    table(out / "census.tsv", ("model", "left_representative", "right_representative", "canonical_smiles",
          "descriptor", "rule", "signed_result", "left_occurrences", "right_occurrences", "rdkit_vector"), census)
    return sites, predictions, rd


def measure(path, work, cp, sites, paths, names, predictions, rd, far=None):
    records, titles = structure_input(path, work)
    vectors = centres_labels(work, cp, records, titles)
    check(vectors, [(n, rd[n]) for n in names])
    obs = run_java(work, "-cp", cp, "com.simolecule.centres.SharedRingJunctions",
                   path, sites[51], *(",".join(map(str, p)) for p in paths)).splitlines()
    near = (sites[51], sites[41], sites[42])
    queries = [near] if far is None else [near, far]
    line = " ".join(":".join(map(str, q)) for q in queries)
    traces = subprocess.run(["java", "-Xmx256m", "-cp", cp, "com.simolecule.centres.LateIsotopeTrace",
                             str(path)], input=(line + "\n") * len(names), text=True, check=True,
                            capture_output=True, env={"PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"},
                            timeout=120).stdout.splitlines()
    check(len(traces), len(names) * len(queries))
    result = []
    for i, (name, observed) in enumerate(zip(names, obs, strict=True)):
        desc, rule, sign, laux, raux = predictions[name]
        check(observed.split("\t"), [name, desc, laux, raux])
        prefixes = []
        for j, query in enumerate(queries):
            *indices, letter, values = traces[i*len(queries)+j].split("\t")
            check((tuple(map(int, indices)), letter), ((i, *query), desc))
            expected = [0] * STAGES.index(rule) + [sign] if j == 0 else [1]
            check(list(map(int, values.split(","))), expected)
            prefixes.append(values)
        result.append((name, desc, *prefixes, laux, raux, rd[name]))
    return result


def long_ring_panel(out, predictions):
    path = out / "macrocycles.smi"
    models = {}
    with path.open("w") as stream:
        for left, right in product(CANONICAL, repeat=2):
            smi, mol, sites = molecule(left, right, spacing=12)
            name = mol.GetProp("_Name")
            if not models:
                constitution(mol, sites, 12)
            values = labels(mol)
            expected = predictions[name][0]
            check(values[sites[51]], "z" if expected == "seqCis" else expected)
            models[name] = encode(values)
            stream.write(f"{smi}\t{name}\n")
    return sites, [arm_path(mol, sites, s) for s in (0, 1)], models


def frozen_pair(out, raw, sites, rd, args):
    # Invert only the left distal CH(Me), exchanging its H and Me ray directions.
    # Rotate the entire methyl group around J; preserve both J-H and J-Me distances.
    first, second = "0001-0100", "0011-0100"
    mol = coordinate_mol(raw[first])[0]
    conformer = mol.GetConformer()
    xyz = conformer.GetPositions()
    j = sites[61]
    neighbors = mol.GetAtomWithIdx(j).GetNeighbors()
    methyl, = (a for a in neighbors if a.GetAtomicNum() == 6
               and sum(b.GetAtomicNum() == 6 for b in a.GetNeighbors()) == 1)
    h, = (a.GetIdx() for a in neighbors if a.GetAtomicNum() == 1)
    group = [methyl.GetIdx(), *(b.GetIdx() for b in methyl.GetNeighbors() if b.GetAtomicNum() == 1)]
    check(len(group), 4)
    me_ray, h_ray = xyz[group[0]] - xyz[j], xyz[h] - xyz[j]
    u, v = me_ray / np.linalg.norm(me_ray), h_ray / np.linalg.norm(h_ray)
    n = np.cross(u, v)
    sine, cosine = np.linalg.norm(n), np.dot(u, v)
    n /= sine
    for i in group:
        r = xyz[i] - xyz[j]
        rotated = r*cosine + np.cross(n, r)*sine + n*(n@r)*(1-cosine)
        conformer.SetAtomPosition(i, xyz[j] + rotated)
    conformer.SetAtomPosition(h, xyz[j] + u*np.linalg.norm(h_ray))
    mol.SetProp("_Name", second)
    modified = coordinate_block(mol, conformer)
    restored = coordinate_mol(modified)[0]
    changed = np.flatnonzero(np.any(restored.GetConformer().GetPositions() != xyz, axis=1)).tolist()
    check(set(changed), {*group, h})
    check(geometry_passes(restored, alkene_torsions(restored)), True)
    path = out / "frozen.sdf"
    path.write_text(raw[first] + "$$$$\n" + modified + "$$$$\n")
    jmol = read_jmol(path, args.jmol, args.sources)
    rows = []
    for name, block in blocks(path).items():
        model = coordinate_mol(block)[0]
        vector = labels(model)
        check(encode(vector), rd[name])
        for i, (desc, rule) in sorted(jmol[name].items()):
            check(desc, vector.get(i, "-"))
            rows.append((name, i, i in changed, desc, rule))
        check(jmol[name][sites[51]], ("Z", "4b") if name == first else ("E", "4c"))
    table(out / "frozen.tsv", ("model", "atom", "coordinate_changed_between_records",
                              "jmol_descriptor", "jmol_rule"), rows)
    return path, [first, second]


def run(args):
    check(rdBase.rdkitVersion, "2025.09.6")
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    sdf = args.sdf.resolve()
    if args.scaffold_sdf:
        generate(args.scaffold_sdf, sdf)
    sites, predictions, rd = prepare(out)
    prototype = molecule("0000", "0000")[1]
    paths = [arm_path(prototype, sites, side) for side in (0, 1)]
    macro_sites, macro_paths, macro_rd = long_ring_panel(out, predictions)
    raw = blocks(sdf)
    frozen, frozen_names = frozen_pair(out, raw, sites, rd, args)
    names = [f"{l}-{r}" for l, r in product(CANONICAL, repeat=2)]
    check(set(raw), set(names))
    # Preserve the SDF reader's actual order through both independent readers.
    coordinate_names = list(raw)
    with TemporaryDirectory() as directory:
        work = Path(directory)
        stock, candidate = classpaths(work, args.centres, args.sort_source)
        run_java(work, "-m", "jdk.compiler/com.sun.tools.javac.Main", "-proc:none", "-cp", stock,
                 "-d", work, HERE / "LateIsotopeTrace.java", HERE / "SharedRingJunctions.java")
        site_rows = []
        far_queries = set()
        for start in range(0, len(names), 8):
            batch = names[start:start+8]
            chunk = work / "batch.sdf"
            chunk.write_text("".join(raw[n] + "$$$$\n" for n in batch))
            jmol = read_jmol(chunk, args.jmol, args.sources)
            for name in batch:
                mol = coordinate_mol(raw[name])[0]
                _, ref, _ = molecule(*name.split("-"))
                explicit = Chem.AddHs(ref)
                check(atom_table(mol), atom_table(explicit))
                check(bond_table(mol), bond_table(explicit))
                check(geometry_passes(mol, alkene_torsions(mol)), True)
                (cos_l, cos_r), ends = carrier_cosines(mol, sites)
                check(cos_l > .99 and cos_r < -.99, True)
                far_queries.add((sites[50], ends[6], ends[1]))
                values = labels(mol)
                check(encode(values), rd[name])
                check(jmol[name][sites[50]][1], "1a")
                check(jmol[name][sites[51]][1], predictions[name][1])
                for i, (desc, rule) in sorted(jmol[name].items()):
                    check(desc, values.get(i, "-"))
                    site_rows.append((name, i, desc, rule, f"{cos_l:.6f}", f"{cos_r:.6f}"))
        table(out / "coordinates.tsv", ("model", "atom", "jmol_descriptor", "jmol_rule",
                                       "cos_K_left", "cos_K_right"), site_rows)
        check(len(far_queries), 1)
        for policy, base in (("stock", stock), ("inherited", candidate)):
            cp = os.pathsep.join((str(work), base))
            far = next(iter(far_queries))
            datasets = ((out / "panel.smi", sites, paths, list(predictions), rd, None, "smiles"),
                        (sdf, sites, paths, coordinate_names, rd, far, "3d"),
                        (frozen, sites, paths, frozen_names, rd, far, "frozen"),
                        (out / "macrocycles.smi", macro_sites, macro_paths, list(macro_rd), macro_rd,
                         None, "macrocycles"))
            for path, site_ids, routes, ids, vectors, other_end, tag in datasets:
                rows = measure(path, work, cp, site_ids, routes, ids, predictions, vectors, other_end)
                fields = ["model", "descriptor", "branched_end_prefix"]
                if other_end is not None:
                    fields.append("other_end_prefix")
                table(out / f"{policy}-{tag}.tsv", (*fields, "left_occurrences", "right_occurrences",
                                                    "descriptor_vector"), rows)
    print("Verified 256 drawings, 64 distinct C34H60 structures, all 2,176 coordinate carbon "
          "readings, the five-atom coordinate exchange, and all 64 C78H148 homologues. "
          "Both signed Centres policies agree. Canonical cases: 32/20/4/8 at 4a/4b/4c/5.")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for opt in ("sdf", "centres", "sort-source", "jmol", "sources", "out"):
        cli.add_argument("--"+opt, type=Path, required=True)
    cli.add_argument("--scaffold-sdf", type=Path, help="regenerate --sdf from the pinned earlier scaffold")
    run(cli.parse_args())
