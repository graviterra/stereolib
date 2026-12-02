"""Re-read the frozen donor panels and check three families by signed volumes."""
from collections import Counter
import json
from pathlib import Path
from tempfile import TemporaryDirectory

import rdkit
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_alkene_auxiliaries import pairing
from random_ring_screen import molfile, reference

PANELS = Path(__file__).parent / "random-rings/alkene-auxiliaries/donor-panels.jsonl"


def is_r(points, first, second, third, fourth):
    origin = points[fourth]
    a, b, c = ([x - y for x, y in zip(points[i], origin, strict=True)]
               for i in (first, second, third))
    volume = sum(a[i] * (b[(i + 1) % 3] * c[(i + 2) % 3] - b[(i + 2) % 3] * c[(i + 1) % 3])
                 for i in range(3))
    if volume == 0:
        raise ValueError("flat donor in frozen coordinates")
    return volume < 0


def hydrogen(graph, atom):
    return next(b if a == atom else a for a, b, _ in graph["bonds"]
                if atom in (a, b) and max(a, b) >= graph["carbons"])


def four_priority(graph, points):
    # Near and far occurrences of a proximal methyl-bearing carbon exchange
    # the real focus and its terminal copy. The inner two frames stay fixed.
    def hand(a, b, c, donor):
        return is_r(points, a, b, c, hydrogen(graph, donor))

    p = hand(4, 0, 8, 3)
    q = hand(3, 5, 9, 4)
    r = hand(7, 5, 10, 6)
    s = hand(6, 11, 0, 7)

    def key(seq):
        return ([v == seq[0] for v in seq], seq[0])

    return key([p, q, r, s]), key([not s, r, q, not p])


def dependent_priority(graph, points):
    keys = []
    for hub, a, b in [(7, 9, 13), (8, 17, 21)]:
        x, y = [is_r(points, hub, v + 2, v + 1, hydrogen(graph, v)) for v in (a, b)]
        if x == y:
            keys.append((0, False, x))
        else:
            hi, lo = (a, b) if x else (b, a)
            keys.append((1, is_r(points, hi, lo, 0, hydrogen(graph, hub)), False))
    return keys


def population_priority(graph, points):
    keys = []
    for hub, donors in [(7, (9, 13, 17)), (8, (21, 25, 29))]:
        count_r = sum(is_r(points, hub, v + 2, v + 1, hydrogen(graph, v)) for v in donors)
        # Rule 4b chooses the majority as reference. If the majority sizes
        # agree, the number of R occurrences decides the fixed-reference pass.
        keys.append((max(count_r, 3 - count_r), count_r))
    return keys


def volume_labels(graph, points):
    if graph["name"] == "four":
        key, rays = four_priority, (0, 1, 3, 7, 2, hydrogen(graph, 1))
    else:
        key = {"population": population_priority, "dependent": dependent_priority}[graph["name"]]
        rays = (0, 1, 7, 8, 2, 5)
    choices = []
    for table in (points, [[-x, y, z] for x, y, z in points]):
        left, right = key(graph, table)
        choices.append((left > right) - (left < right))
    if choices == [0, 0]:
        return ["-", "-"]
    if 0 in choices:
        raise ValueError("mirror changed whether the ligand comparison tied")
    side = pairing(points, *rays)
    result = ["Z" if (x > 0) == side else "E" for x in choices]
    return [v.lower() for v in result] if choices[0] != choices[1] else result


def rdkit_label(case, mirror):
    mol = Chem.MolFromMolBlock(molfile(case, mirror), removeHs=False)
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    bond = mol.GetBondBetweenAtoms(0, 1)
    return bond.GetProp("_CIPCode") if bond.HasProp("_CIPCode") else "-"


def main():
    if rdkit.__version__ != "2025.09.6":
        raise ValueError("replay requires RDKit 2025.09.6")
    graphs = [json.loads(row) for row in PANELS.read_text().splitlines()]
    expected_panels = {"four": 16, "paired": 16, "shared": 4, "endo": 16,
                       "bluebook": 4, "mixed": 32, "population": 16, "dependent": 64}
    if len(graphs) != len(expected_panels) or {g["name"]: len(g["samples"]) for g in graphs} != expected_panels:
        raise ValueError("donor panel identities or sample counts changed")
    cases, saved = [], {}
    volume_readings = 0
    for g in graphs:
        for s in g["samples"]:
            key = f"{g['name']}-{s['seed']}"
            case = dict(name=key, roots=[], bonds=g["bonds"], points=s["points"],
                        atoms=["C"] * g["carbons"] + ["H"] * (len(s["points"]) - g["carbons"]))
            if g["name"] in ("four", "population", "dependent"):
                if volume_labels(g, s["points"]) != s["jmol"]:
                    raise ValueError(f"independent donor derivation disagrees on {key}")
                volume_readings += 2
            if [rdkit_label(case, mir) for mir in (False, True)] != s["rdkit"]:
                raise ValueError(f"RDKit replay changed on {key}")
            cases.append(case)
            saved.update({(key, "bond", view): label for view, label in zip(
                ("original", "mirror"), s["jmol"], strict=True)})
    if len(cases) != 168 or len(saved) != 336 or volume_readings != 192:
        raise ValueError("donor case, view or signed-volume coverage changed")
    with TemporaryDirectory() as tmp:
        if reference(cases, Path(tmp)) != saved:
            raise ValueError("Jmol replay changed")
    counts = Counter((a == b) for g in graphs for s in g["samples"]
                     for a, b in zip(s["rdkit"], s["jmol"], strict=True))
    if counts[True] != 236 or sum(counts.values()) != 336:
        raise ValueError("donor RDKit agreement count changed")
    print(f"{len(cases)} coordinate tables, {len(saved)} Jmol readings, "
          f"{counts[True]}/{len(saved)} RDKit agreement")


if __name__ == "__main__":
    main()
