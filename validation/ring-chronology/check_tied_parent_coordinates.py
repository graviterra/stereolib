"""Validate twelve parity-free C102H184 coordinate models of parent-fork priority.

Six independent relaxed models and their coordinate reflections are read by
Jmol, RDKit, stock Centres and the candidate sorter. The first two models
retain the literal child descriptors at both forks and exchange the fork classes.
"""

import argparse
import os
import re
import sys
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np
from check_endocyclic_carrier_controls import carrier_cosines
from check_hanson_duplicate_history import check, java, read_labels
from check_late_isotope_endocyclic_3d import blocks, coordinate_mol, read_jmol
from check_late_isotope_jmol import atom_table, bond_table
from check_late_isotope_transfer import check_stock_comparisons, drawing, encode, labels
from check_three_child_ring import component, embedded, place, refined, write_table
from check_tied_parent_priority import BRANCH_TAGS, child, controls, verify_constitution
from check_unmarked_rule4a_rings import PARENT_HASH
from rdkit import Chem, rdBase
from rdkit.Chem.rdMolDescriptors import CalcMolFormula
from refine_endocyclic_rule4a_coordinates import alkene_torsions, geometry_passes

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from centres_rule4a_inheritance import classpaths

NAMES = (
    "same-auxiliaries-pseudo-left",
    "same-auxiliaries-pseudo-right",
    "same-auxiliaries-invert-forks",
    "same-auxiliaries-reverse-alkene",
    "singleton-exposed",
    "singleton-preempted",
)
# In the original, unreflected structures. A Cartesian reflection exchanges R/S.
FORK_AUX = (
    ("r", "R"),
    ("R", "r"),
    ("s", "S"),
    ("r", "R"),
    ("Unknown", "Unknown"),
    ("Unknown", "S"),
)
MIRROR = {"R": "S", "S": "R"}


def original_models():
    cases = {rec.name: rec for rec in controls()}
    return [cases[name] for name in NAMES]


def reflected(block):
    lines = block.splitlines()
    lines[0] += "-reflected"
    for i in range(4, 4 + int(lines[3][:3])):
        lines[i] = f"{-float(lines[i][:10]):10.4f}" + lines[i][10:]
    return "\n".join(lines) + "\n"


def graft(rec, parent, old_sites, sites, seed):
    mol = Chem.MolFromSmiles(rec.drawing())
    for atom in mol.GetAtoms():
        atom.SetAtomMapNum(0)
    mol.SetProp("_Name", rec.name)
    reference = parent.GetConformer().GetPositions()
    xyz = np.zeros((mol.GetNumAtoms(), 3))
    core = component(mol, 0, [sites[31], sites[32]])
    template = component(parent, 0, [old_sites[31], old_sites[32]])
    check(len(core), len(template))
    xyz[core] = reference[template]
    filled = set(core)
    for side, arm in enumerate((rec.left, rec.right)):
        carrier, fork = (sites[t + side] for t in (41, 31))
        # The fragment atom order follows the SMILES order at the quaternary fork.
        children = [sites[t + side] for t in reversed(BRANCH_TAGS)]
        hub = embedded(f"C[C{rec.fork_hand}](F)(Cl)Br", seed + side)
        rays = hub[2:] - hub[1]
        hub[2:] = hub[1] + 1.54 * rays / np.linalg.norm(rays, axis=1)[:, None]
        xyz[[fork, *children]] = place(
            hub, xyz[carrier], reference[old_sites[31 + side]], xyz[sorted(filled - {carrier})]
        )
        filled.update((fork, *children))
        for j, (atom, tail, signature) in enumerate(
            zip(children, ("CC", "C1CC1", "C1CC1"), reversed(arm), strict=True)
        ):
            fragment = embedded("C" + child(2, tail, signature), seed + side * 4 + j)
            branch = component(mol, atom, [fork])
            check(branch, list(range(atom, atom + len(fragment) - 1)))
            xyz[branch] = place(fragment, xyz[fork], xyz[atom], xyz[sorted(filled - {fork, atom})])
            filled.update(branch)
    check(len(filled), len(xyz))
    conf = Chem.Conformer(len(xyz))
    for i, position in enumerate(xyz):
        conf.SetAtomPosition(i, position)
    mol.AddConformer(conf)
    return refined(Chem.AddHs(mol, addCoords=True))


def generate(parents, dest):
    check(sha256(parents.read_bytes()).hexdigest(), PARENT_HASH)
    templates = blocks(parents)
    panel = []
    for rec in original_models():
        sites = verify_constitution(rec.drawing())
        key = f"three-classes-ring9-flip{int(rec.flip)}-swap0-C"
        parent = Chem.RemoveHs(coordinate_mol(templates[key])[0])
        _, old = drawing(9, rec.flip, False, True)
        for seed in range(18, 42):
            block = graft(rec, parent, old, sites, seed)
            if block:
                panel.extend((block, reflected(block)))
                break
        else:
            raise ValueError(f"No conformer retained geometry and all assignments for {rec.name}")
    dest.write_text("".join(block + "$$$$\n" for block in panel))


def measure(args):
    if not __debug__:
        raise ValueError("The signed tracer requires assertions enabled")
    check(rdBase.rdkitVersion, "2025.09.6")
    raw = blocks(args.sdf)
    expected = {}
    for rec, fork_aux in zip(original_models(), FORK_AUX, strict=True):
        check(raw[rec.name + "-reflected"], reflected(raw[rec.name]))
        for mirror in (False, True):
            name = rec.name + ("-reflected" if mirror else "")
            smiles = re.sub(r":\d+(?=\])", "", rec.drawing())
            if mirror:
                smiles = re.sub(r"@@?", lambda m: "@" if m[0] == "@@" else "@@", smiles)
            expected[name] = rec, fork_aux, mirror, Chem.AddHs(Chem.MolFromSmiles(smiles))
    check(set(raw), set(expected))
    jm = read_jmol(args.sdf, args.jmol, args.sources)
    sites = verify_constitution(original_models()[0].drawing())
    near, far, left, right = (sites[t] for t in (51, 50, 41, 42))
    paths = [",".join(str(sites[t + s]) for t in (41, 31, *BRANCH_TAGS)) for s in (0, 1)]
    args.out.mkdir(exist_ok=True, parents=True)
    endpoints, atoms, traces, vectors = [], [], [], {}
    with TemporaryDirectory() as dirname:
        work = Path(dirname)
        stock, inherited = classpaths(work, args.centres, args.sort_source)
        java(
            "-m",
            "jdk.compiler/com.sun.tools.javac.Main",
            "-proc:none",
            "-cp",
            stock,
            "-d",
            work,
            Path(__file__).with_name("UnmarkedForkRows.java"),
        )

        def read_live(cp):
            log = java(
                "-cp",
                os.pathsep.join((str(work), cp)),
                "com.simolecule.centres.UnmarkedForkRows",
                args.sdf.resolve(),
                near,
                *paths,
                "--with-parents",
            )
            rows = [s.split("\t") for s in log.splitlines()]
            check([r[0] for r in rows], list(raw))
            return {r[0]: r for r in rows}

        live = [read_live(cp) for cp in (stock, inherited)]
        for name, block in raw.items():
            rec, fork_aux, mirror, reference = expected[name]
            mol, _ = coordinate_mol(block)
            check(CalcMolFormula(mol), "C102H184")
            check(atom_table(mol), atom_table(reference))
            check(bond_table(mol), bond_table(reference))
            check(geometry_passes(mol, alkene_torsions(mol)), True)
            axis = mol.GetBondBetweenAtoms(near, far)
            check(min(len(r) for r in mol.GetRingInfo().BondRings() if axis.GetIdx() in r), 9)
            xyz = mol.GetConformer().GetPositions()
            distances = np.linalg.norm(xyz[:, None] - xyz[None, :], axis=-1)
            min_distance = distances[Chem.GetDistanceMatrix(mol) > 2].min()
            cosines, carriers = carrier_cosines(mol, sites)
            check(
                cosines[0] * (-1) ** rec.flip > 0.96 and cosines[1] * (-1) ** rec.flip < -0.96, True
            )
            descriptor = "Z" if cosines[0 if rec.sign == 1 else 1] > 0 else "E"
            rd = labels(mol)
            check(rd, labels(reference))
            check((rd[near], rd[far]), (descriptor, descriptor))
            check((jm[name][near], jm[name][far]), ((descriptor, "4a"), (descriptor, "1a")))
            check(len(jm[name]), 102)
            for i, (desc, rule) in sorted(jm[name].items()):
                check(rd.get(i, "-"), desc)
                atoms.append((name, i, desc, rule))
            vectors[name] = encode(rd)
            relabel = MIRROR if mirror else {}
            hand = lambda d, mapping=relabel: mapping.get(d, d)
            child_left = (
                ("S", "R", "Unknown")
                if name.startswith("same-auxiliaries")
                else ("Unknown", "Unknown", "S")
            )
            child_right = child_left if name.startswith("same-auxiliaries") else ("Unknown",) * 3
            for policy in live:
                row = policy[name]
                check(
                    (row[1], row[2], row[5]),
                    (descriptor, ",".join(map(hand, child_left)), ",".join(map(hand, child_right))),
                )
                check(row[8:], list(map(hand, ("R", fork_aux[0], "S", fork_aux[1]))))
            endpoints.append(
                (
                    name,
                    descriptor,
                    rec.sign,
                    *[f"{v:.6f}" for v in cosines],
                    f"{min_distance:.6f}",
                    *jm[name][near],
                    jm[name][far][1],
                    *live[0][name][8:],
                )
            )
            traces.append(
                [
                    ((near, left, right), descriptor, [0, 0, 0, 0, rec.sign]),
                    ((far, carriers[6], carriers[1]), descriptor, [1]),
                ]
            )
        for policy, cp in (("stock", stock), ("inherited", inherited)):
            check(read_labels(cp, args.sdf.resolve(), len(raw)), vectors)
            check_stock_comparisons(
                args.sdf.resolve(), cp, traces, args.out / f"{policy}-prefixes.tsv"
            )
    write_table(
        args.out,
        "endpoints.tsv",
        "name descriptor left_priority cosine_left cosine_right nonbonded_min_A Jmol Jmol_branched_rule Jmol_CH_rule carrier_L fork_L carrier_R fork_R",
        endpoints,
    )
    write_table(args.out, "atoms.tsv", "name atom_zero_based agreed_label Jmol_rule", atoms)
    print(
        "12 coordinate-only C102H184 models, 1,224 carbon comparisons, both signed alkene-end traces in both Centres policies; all agree."
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("sdf", "centres", "sort-source", "jmol", "sources", "out"):
        cli.add_argument("--" + arg, type=Path, required=True)
    cli.add_argument(
        "--parents",
        type=Path,
        help="regenerate the coordinate panel from the pinned ring coordinate archive",
    )
    args = cli.parse_args()
    if args.parents:
        generate(args.parents, args.sdf)
    measure(args)
