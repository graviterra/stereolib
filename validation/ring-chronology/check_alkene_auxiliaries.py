"""Compare the paired-path geometry laws with RDKit and Jmol on the frozen Cartesian inputs."""
from collections import Counter
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_figure14_regeneration import LAUNCHER, pinned_jmol_inputs
from random_ring_screen import molfile

CASES = Path(__file__).parent / "random-rings/alkene-auxiliaries/cases.jsonl"
# Near and far physical references, before any CIP priority is chosen.
FRAMES = {
    "nested-bridge": [(0, 1, 3, 9, 2, 29), (5, 15, 4, 6, 16, 19), (16, 17, 15, 51, 18, 52),
                      (19, 20, 15, 56, 21, 57), (11, 22, 10, 12, 23, 26),
                      (23, 24, 22, 61, 25, 62), (26, 27, 22, 66, 28, 67)],
    "nested": [(0, 6, 1, 5, 7, 23), (3, 8, 2, 4, 9, 12),
               (9, 10, 8, 27, 11, 28), (12, 13, 8, 32, 14, 33)],
    "bluebook": [(0, 4, 1, 3, 5, 12), (2, 6, 1, 3, 7, 16)],
    "joined": [(0, 10, 2, 6, 11, 32), (15, 1, 14, 41, 5, 9)],
    "fused": [(0, 1, 2, 10, 9, 17), (5, 6, 4, 24, 7, 25), (13, 14, 12, 38, 15, 39)],
}


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def pairing(points, p, q, a, b, x, y):
    def vector(i, j):
        return [t-s for s, t in zip(points[i], points[j], strict=True)]

    axis = vector(p, q)

    def side(i, j):
        u, v = vector(p, i), vector(q, j)
        return dot(axis, axis)*dot(u, v) - dot(axis, u)*dot(axis, v)

    values = [side(a, x), -side(a, y), -side(b, x), side(b, y)]
    if min(values) > 0:
        return True
    if max(values) < 0:
        return False
    raise ValueError("ambiguous four-ray frame")


def bridge_sequence(points, arm3_cis):
    """Jmol notation for the Rule 5 result from the branch-3 order 1,8,14,H30."""
    h = points[30]
    u, v, w = ([a - b for a, b in zip(points[i], h, strict=True)] for i in (1, 8, 14))
    volume = sum(u[i] * (v[(i + 1) % 3] * w[(i + 2) % 3] - v[(i + 2) % 3] * w[(i + 1) % 3])
                 for i in range(3))
    if volume == 0:
        return "-"
    arm3_is_r = volume < 0
    return "z" if arm3_is_r == arm3_cis else "e"


def compare(directory):
    directory = directory.resolve()
    jar, _ = pinned_jmol_inputs(directory)
    launcher = directory / LAUNCHER

    expected = {}
    commands = []
    labels = ("E", "Z")
    rdkit_counts = Counter()
    for graph in [*map(json.loads, CASES.read_text().splitlines()),
                  *(json.loads(CASES.with_name(f).read_text()) for f in ("nested.json", "nested-bridge.json"))]:
        family = graph["family"]
        if rdkit.__version__ != graph["rdkit"]:
            raise ValueError(f"fixture requires RDKit {graph['rdkit']}")
        if family == "nested":
            original = graph["samples"][0]["points"]
            mobile = {11, 28, 29, 30, 31, 14, 33, 34, 35, 36}
            for sample in graph["samples"]:
                if any(before != after for i, (before, after) in
                       enumerate(zip(original, sample["points"], strict=True)) if i not in mobile):
                    raise ValueError("nested control moved a fixed atom")
        samples = graph["samples"]
        if family == "nested-bridge":
            samples = samples + [dict(sample, name=sample["name"] + "-mirror",
                                      points=[[-x, y, z] for x, y, z in sample["points"]])
                                 for sample in samples]
        for sample in samples:
            name = f"{sample['name']}-{sample['seed']}"
            points = sample["points"]
            n = graph["carbons"]
            block = molfile(dict(name=name, points=points, bonds=graph["bonds"],
                                 atoms=["C"]*n + ["H"]*(len(points)-n)), False)
            (directory / f"{name}.mol").write_text(block)
            commands.extend([f'load "{name}.mol"', "set cipRule6Full false", "calculate chirality"])
            mol = Chem.MolFromMolBlock(block, removeHs=False)
            Chem.RemoveStereochemistry(mol)
            Chem.AssignStereochemistryFrom3D(mol)
            rdCIPLabeler.AssignCIPLabels(mol)
            bits = [pairing(points, *f) for f in FRAMES[family]]
            if family == "nested-bridge":
                c, a, x, xx, b, y, yy = bits
                if x == xx or y == yy:
                    raise ValueError("expected opposing propenyls on each fork")
                left, right = a == x, b == y
                target = bridge_sequence(points, c) if left == right else labels[c == left]
                predicted = [target, labels[left], labels[x], labels[xx], labels[right], labels[y], labels[yy]]
            elif family == "nested":
                a, b, x, y = bits
                outer = "-" if x == y else labels[a == (b == x)]
                predicted = [outer, outer, labels[x], labels[y]]
            elif family == "fused":
                c, x, y = bits
                predicted = ["-" if x == y else labels[c], labels[x], labels[y]]
            else:
                predicted = [labels[bits[0] == bits[1]]]*2
            for (p, q), answer, saved in zip(graph["axes"], predicted, sample["reader"], strict=True):
                bond = mol.GetBondBetweenAtoms(p, q)
                value = bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "-"
                if value != saved:
                    raise ValueError(f"RDKit replay changed on {name} {p}={q}")
                rdkit_counts[family, value == answer] += 1
                key = f"{name}/{p}-{q}"
                expected[key] = (family, answer)
                commands.append(f'print "AUX {key} [" + {{atomno={p+1}}}.chirality + "," + '
                                f'{{atomno={q+1}}}.chirality + "]"')

    script = directory / "read.spt"
    script.write_text("\n".join([*commands, 'print "AUX_DONE"', ""]))
    result = subprocess.run(["java", "-Xmx384m", "-Djava.awt.headless=true", "-cp", str(jar),
                             str(launcher), "-nos", str(script)], cwd=directory, check=True,
                            capture_output=True, text=True, timeout=180)
    log = (result.stdout + result.stderr).splitlines()
    if log.count("AUX_DONE") != 1 or any("script ERROR" in line for line in log):
        raise ValueError("incomplete Jmol replay")
    jmol_counts = Counter()
    differences = {}
    for line in log:
        if line.startswith("AUX "):
            _, key, raw = line.split()
            family, answer = expected.pop(key)
            left, right = raw.removeprefix("[").removesuffix("]").split(",")
            if (left or "-") != answer or left != right:
                differences[key] = (answer, left, right)
                print(f"{key}  predicted {answer}  Jmol {raw}")
            jmol_counts[family, (left or "-") == answer and left == right] += 1
    if expected:
        raise ValueError(f"missing Jmol readings {list(expected)}")
    if differences:
        raise ValueError(f"changed Jmol results {differences}")
    for family, total in (("bluebook", 12), ("joined", 12), ("fused", 72), ("nested", 16), ("nested-bridge", 42)):
        print(f"{family}  RDKit {rdkit_counts[family, True]}/{total}  "
              f"Jmol {jmol_counts[family, True]}/{total}")
        if sum(jmol_counts[family, bit] for bit in (False, True)) != total:
            raise ValueError(f"incomplete Jmol results for {family}")


if __name__ == "__main__":
    with TemporaryDirectory() as scratch:
        compare(Path(scratch))
