"""Check cyclic bond geometry independently and replay the OPSIN naming experiment."""

import argparse
import hashlib
import json
import math
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolTransforms

from random_ring_screen import molfile

FIXTURES = Path(__file__).parent / "random-rings" / "cyclic-alkene-configuration"
OPSIN_SHA = "300f6635384eb0971c5c9814cadd8de7f68c12d8e646650e1253a4056d8caf45"


def ring_side(bond):
    """Read the relative geometry of the ring arms from assigned SMILES stereo references."""
    stereo = bond.GetStereo()
    if stereo not in {Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOE,
                      Chem.BondStereo.STEREOCIS, Chem.BondStereo.STEREOTRANS}:
        raise ValueError("missing alkene stereochemistry")
    a, b = bond.GetStereoAtoms()
    mol = bond.GetOwningMol()
    same_type = (mol.GetBondBetweenAtoms(bond.GetBeginAtomIdx(), a).IsInRing()
                 == mol.GetBondBetweenAtoms(bond.GetEndAtomIdx(), b).IsInRing())
    same_side = stereo in {Chem.BondStereo.STEREOZ, Chem.BondStereo.STEREOCIS}
    return "cis" if same_side == same_type else "trans"


def check_names(jar):
    if hashlib.sha256(jar.read_bytes()).hexdigest() != OPSIN_SHA:
        raise ValueError("expected the OPSIN 2.10.0 CLI release jar")
    frozen = (FIXTURES / "opsin.tsv").read_text().splitlines()
    names = [row.split("\t")[0] for row in frozen]
    with TemporaryDirectory() as work:
        source, output = (Path(work) / file for file in ("names.txt", "products.smi"))
        source.write_text("\n".join(names) + "\n")
        subprocess.run(["java", "-Xmx384m", "-jar", str(jar.resolve()), "-osmi",
                        str(source), str(output)], check=True, capture_output=True, text=True)
        smiles = output.read_text().splitlines()
    for name, smi, row in zip(names, smiles, frozen, strict=True):
        mol = Chem.MolFromSmiles(smi)
        bond, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        side = ring_side(bond)
        ring_size, = [len(cycle) for cycle in mol.GetRingInfo().AtomRings()]
        chain_length = mol.GetNumHeavyAtoms() - ring_size
        predicted = "cis" if name.startswith("(Z)") == (chain_length < ring_size) else "trans"
        if side != predicted or "\t".join((name, smi, side)) != row:
            raise ValueError(f"{name} gave {smi}, ring {side}, predicted {predicted}")
    print(f"OPSIN reproduced {len(names)} names and the predicted physical crossover.")


def check_cases(replay):
    frozen = (FIXTURES / "cases.expected.tsv").read_text().splitlines()
    if replay.read_text().splitlines() != frozen:
        raise ValueError("Lean case output differs from the stored observations")
    graphs = {g["name"]: g for g in map(json.loads, (FIXTURES / "cases.jsonl").read_text().splitlines())}
    for prefix, target, far in (("distal", 22, 36), ("decyl", 56, 16)):
        h, me = (graphs[f"{prefix}-{group}"] for group in ("H", "methyl"))
        n = len(h["atoms"])
        new_atoms = h["atoms"][:] + ["H"] * 3
        new_atoms[target] = "C"
        bonds = {tuple(sorted((a, b))) + (order,) for a, b, order in h["bonds"]}
        methyl_bonds = {tuple(sorted((a, b))) + (order,) for a, b, order in me["bonds"]}
        if (h["atoms"][target] != "H" or me["atoms"] != new_atoms
                or (*sorted((target, far)), 1) not in bonds
                or me["points"][:n] != h["points"] or len(me["points"]) != n + 3
                or methyl_bonds != bonds | {(target, i, 1) for i in range(n, n + 3)}):
            raise ValueError(f"{prefix}: substitution changed another atom, bond or coordinate")
    drawings = {"bluebook-diene": ["Z", "E"], "bluebook-pentaene": ["Z"] * 5,
                "bluebook-dienol": ["E", "Z"]}
    for name, letters in drawings.items():
        rows = [row.split() for row in frozen if row.split()[0] == name]
        if ([row[-1] for row in rows] != letters
                or any(row[-3].split("/") != [letter] * 4 or row[-2] != letter
                       for row, letter in zip(rows, letters, strict=True))):
            raise ValueError(f"{name}: published bond assignment mismatch")
    print("Both single-site substitutions retain all prior coordinates. All nine published labels match.")


def check_chain_profiles(replay):
    """Compare the three analytical thresholds with the actual Lean molecular keys."""
    old = FIXTURES.parent / "endocyclic-closure"
    graphs = {g["name"]: g for g in map(json.loads, (old / "cases.jsonl").read_text().splitlines())}
    replay_rows = [line.split() for line in replay.read_text().splitlines()]
    if any(len(row) != 8 for row in replay_rows) or len({row[0] for row in replay_rows}) != len(replay_rows):
        raise ValueError("malformed or duplicate closure replay rows")
    results = {name: (bond, size, side, roots, single_copy)
               for name, bond, size, _, side, roots, single_copy, _ in replay_rows}
    if set(graphs) != set(results):
        raise ValueError("missing or unexpected closure records")
    tested = 0
    lengths = set()
    for name, graph in graphs.items():
        mol = Chem.MolFromMolBlock(molfile(graph, False), removeHs=False)
        ring, = mol.GetRingInfo().AtomRings()
        axis, = [b for b in mol.GetBonds() if b.GetBondType() == Chem.BondType.DOUBLE]
        ends = {axis.GetBeginAtomIdx(), axis.GetEndAtomIdx()}
        pendant = {a.GetIdx() for a in mol.GetAtoms() if a.GetAtomicNum() == 6 and a.GetIdx() not in ring}
        attachments = [(v, a.GetIdx()) for v in ring for a in mol.GetAtomWithIdx(v).GetNeighbors()
                       if a.GetIdx() in pendant]
        if len(attachments) != 1 or attachments[0][0] not in ends:
            continue
        if any(sum(a.GetAtomicNum() == 6 for a in mol.GetAtomWithIdx(v).GetNeighbors()) > 2
               for v in pendant):
            continue
        bond, size, side, roots, single_copy = results[name]
        if int(size) != len(ring) or {int(i) for i in bond.split("-")} != ends or side not in {"cis", "trans"}:
            raise ValueError(f"unexpected molecular frame for {name}")
        length = len(pendant)
        predicted = ["Z" if (side == "cis") == ring_wins else "E"
                     for ring_wins in (True, length < len(ring) - 1, length < len(ring))]
        if roots.split("/")[:2] + [single_copy] != predicted:
            raise ValueError(f"{name}: {roots}, {single_copy} disagree with {predicted}")
        tested += 1
        lengths.add((len(ring), length))
    if tested != 33 or len(lengths) != 25:
        raise ValueError("expected 33 linear monoalkyl controls spanning 25 distinct size pairs")
    print(f"All three profile predictions agree with the molecular keys on {tested} records "
          f"covering {len(lengths)} distinct ring/chain length pairs.")


def holdouts(replay):
    expected = (FIXTURES / "holdouts.expected.tsv").read_text().splitlines()
    if replay.read_text().splitlines() != expected:
        raise ValueError("Lean holdout output differs from the stored observations")
    records = [json.loads(line) for line in (FIXTURES / "holdouts.jsonl").read_text().splitlines()]
    if len(records) != 32 or len({row["name"] for row in records}) != 32:
        raise ValueError("expected 32 unique holdout cases")
    rows = {(name, edge): cols for name, edge, *cols in (line.split() for line in expected)}
    if len(rows) != len(expected):
        raise ValueError("duplicate holdout expectation rows")
    compared = matches = absent = omitted = 0
    for row in records:
        m = Chem.MolFromMolBlock(molfile(row, False), removeHs=False)
        Chem.AssignStereochemistryFrom3D(m, replaceExistingTags=True)
        for obj in [*m.GetAtoms(), *m.GetBonds()]:
            if obj.HasProp("_CIPCode"):
                obj.ClearProp("_CIPCode")
        rdCIPLabeler.AssignCIPLabels(m)
        for p, q, order in row["bonds"]:
            if order != 2:
                continue
            size, count, geometry, alternatives, control, preferred = rows.pop((row["name"], f"{p}-{q}"))
            ring, = m.GetRingInfo().AtomRings()
            near, far = ([a.GetIdx() for a in m.GetAtomWithIdx(i).GetNeighbors()
                          if a.GetIdx() in ring and a.GetIdx() != j] for i, j in ((p, q), (q, p)))
            a, = near
            b, = far
            angle = rdMolTransforms.GetDihedralDeg(m.GetConformer(), a, p, q, b)
            if not math.isfinite(angle) or geometry != ("cis" if abs(angle) < 90 else "trans"):
                raise ValueError(f"ring dihedral {row['name']} {p}-{q}: {angle} vs {geometry}")
            if int(size) != len(ring) or int(count) != sum(k == 2 and x in ring and y in ring
                                                          for x, y, k in row["bonds"]):
                raise ValueError("ring topology mismatch")
            compared += 1
            omitted += preferred == "omit"
            actual = m.GetBondBetweenAtoms(p, q)
            if actual.HasProp("_CIPCode"):
                if actual.GetProp("_CIPCode") != alternatives.split("/")[0]:
                    raise ValueError(f"CIP discrepancy {row['name']} {p}-{q}, {alternatives}")
                matches += 1
            else:
                absent += 1
    if rows:
        raise ValueError("unexpected bonds in holdout replay")
    if (compared, matches, absent, omitted) != (95, 95, 0, 18):
        raise ValueError(f"holdout coverage changed: {compared} comparisons, {matches} labels, {absent} absent, {omitted} naming omissions")
    print(f"RDKit confirmed {compared} ring dihedrals and {matches} available CIP labels. "
          f"{absent} RDKit labels absent.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--opsin-jar", type=Path, required=True)
    parser.add_argument("--lean-closure", type=Path, required=True)
    parser.add_argument("--lean-cases", type=Path, required=True)
    parser.add_argument("--lean-holdouts", type=Path, required=True)
    args = parser.parse_args()
    if rdkit.__version__ != "2025.09.6":
        parser.error("use the pinned RDKit 2025.09.6")
    Chem.SetUseLegacyStereoPerception(False)
    check_cases(args.lean_cases)
    check_chain_profiles(args.lean_closure)
    check_names(args.opsin_jar)
    holdouts(args.lean_holdouts)
