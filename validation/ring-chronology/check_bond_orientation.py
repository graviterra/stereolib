"""Replay one reversed C=C record with a frozen tetrahedral and planar stereo specification."""
import argparse
import csv
import json
from pathlib import Path

import rdkit
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler

from check_alkene_auxiliaries import pairing
from check_alkene_donors import volume_labels
from random_ring_screen import molfile


ROOT = Path(__file__).parent / "random-rings"
FIELDS = ["family", "seed", "mirror", "forward", "reverse", "forward_seniors", "reverse_seniors",
          "native_forward", "native_reverse", "fresh", "entered"]


def samples():
    for line in (ROOT / "alkene-auxiliaries/donor-panels.jsonl").read_text().splitlines():
        graph = json.loads(line)
        for sample in graph["samples"]:
            n = len(sample["points"])
            yield graph["name"], sample["seed"], dict(sample, name=graph["name"], bonds=graph["bonds"],
                                                       atoms=["C"]*graph["carbons"] + ["H"]*(n-graph["carbons"]))
    for line in (ROOT / "endocyclic-closure/cases.jsonl").read_text().splitlines():
        case = json.loads(line)
        labels = {"exocyclic-003": "octyl", "didecyl-cis": "didecyl-cis", "didecyl-trans": "didecyl-trans"}
        if case["name"] in labels:
            yield labels[case["name"]], 0, case


def prepared(case, mirror):
    m = Chem.MolFromMolBlock(molfile(case, mirror), removeHs=False)
    if m is None:
        raise ValueError("fixture could not be parsed")
    Chem.RemoveStereochemistry(m)
    return m


def neighbors(m):
    return [[b.GetIdx() for b in a.GetNeighbors()] for a in m.GetAtoms()]


def read(m, p, q):
    bond = m.GetBondBetweenAtoms(p, q)
    for obj in [*m.GetAtoms(), *m.GetBonds()]:
        if obj.HasProp("_CIPCode"):
            obj.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(m)
    if not bond.HasProp("_CIPCode"):
        return "-", "-"
    seniors = json.loads(bond.GetProp("_CIPNeighborOrder"))
    if bond.GetBeginAtomIdx() != p:
        seniors.reverse()
    return bond.GetProp("_CIPCode"), ",".join(map(str, seniors))


def orientations(case, mirror):
    (p, q, _), = [bond for bond in case["bonds"] if bond[2] == 2]
    forward = prepared(case, mirror)
    Chem.AssignStereochemistryFrom3D(forward)
    tags = [a.GetChiralTag() for a in forward.GetAtoms()]
    entries = neighbors(forward)
    a, b = [i for i in entries[p] if i != q]
    x, y = [i for i in entries[q] if i != p]
    # Reflection preserves the side pairing of a fixed physical set of four rays.
    cis = pairing(case["points"], p, q, a, b, x, y)
    values = []
    for reverse in [False, True]:
        bonds = [(j, i, k) if reverse and k == 2 else (i, j, k) for i, j, k in case["bonds"]]
        m = prepared(dict(case, bonds=bonds), mirror)
        bond = m.GetBondBetweenAtoms(p, q)
        if (bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()) != ((q, p) if reverse else (p, q)):
            raise ValueError("reader did not preserve the requested C=C record orientation")
        if entries != neighbors(m):
            raise ValueError("tetrahedral neighbor order changed on reversal")
        native = Chem.Mol(m)
        Chem.AssignStereochemistryFrom3D(native)
        native_label, _ = read(native, p, q)
        for atom, tag in zip(m.GetAtoms(), tags, strict=True):
            atom.SetChiralTag(tag)
        bond.SetStereoAtoms(*((x, a) if reverse else (a, x)))
        bond.SetStereo(Chem.BondStereo.STEREOCIS if cis else Chem.BondStereo.STEREOTRANS)
        m.RemoveAllConformers()
        label, seniors = read(m, p, q)
        values.append((label, seniors, native_label))
    return values, (p, q, a, b, x, y)


def symmetric_labels(case, axis, samples, fresh):
    """Select both local winners at their own roots, or both after partner entry."""
    p, q, a, b, x, y = axis
    sides = []
    for directions in samples:
        if any(label == "-" for label, _, _ in directions):
            return ["-", "-"]
        forward, reverse = [tuple(map(int, row[1].split(","))) for row in directions]
        left, right = (forward[0], reverse[1]) if fresh else (reverse[0], forward[1])
        if left not in (a, b) or right not in (x, y):
            raise ValueError("recorded senior is not an exterior ligand")
        sides.append(pairing(case["points"], p, q, left, b if left == a else a,
                             right, y if right == x else x))
    labels = ["Z" if side else "E" for side in sides]
    return [label.lower() for label in labels] if sides[0] != sides[1] else labels


def compare_lean(rows, path):
    def key(row):
        return row["family"], int(row["seed"]), int(row["mirror"])

    rd = {key(row): row for row in (dict(zip(FIELDS, values, strict=True)) for values in rows)}
    with path.open() as stream:
        lean_rows = list(csv.DictReader(stream, delimiter="\t"))
    lean = {key(row): row for row in lean_rows}
    if len(lean) != len(lean_rows) or lean.keys() != rd.keys():
        raise ValueError("Lean and RDKit tables have different fixture identities")
    volume = {}
    for line in (ROOT / "alkene-auxiliaries/donor-panels.jsonl").read_text().splitlines():
        graph = json.loads(line)
        for sample in graph["samples"]:
            if graph["name"] in ("four", "dependent", "population"):
                labels = volume_labels(graph, sample["points"])
                for i, label in enumerate(labels):
                    volume[graph["name"], sample["seed"], i] = label
    mismatches = {"Lean only": 0, "RDKit only": 0, "opposite": 0, "mixed": 0}
    for k, actual in rd.items():
        model = lean[k]
        observed_change = actual["forward"] != actual["reverse"]
        predicted_change = model["forward"] != model["reverse"]
        if observed_change != predicted_change:
            raise ValueError(f"root sensitivity disagreement at {k}")
        if actual["forward"] != actual["native_forward"] or actual["reverse"] != actual["native_reverse"]:
            raise ValueError(f"coordinate perception changed the frozen-frame result at {k}")
        if k in volume and model["fresh"] != volume[k]:
            raise ValueError(f"fresh-root comparison disagrees with signed tetrahedral volumes at {k}")
        agreed = all(actual[c] == model[c] for c in ("forward", "reverse", "forward_seniors", "reverse_seniors",
                                                      "fresh", "entered"))
        if agreed:
            continue
        if observed_change or k[0] in ("octyl", "didecyl-cis", "didecyl-trans"):
            raise ValueError(f"directional witness disagrees with molecular replay at {k}")
        if model["forward"] == "-" and actual["forward"] != "-":
            mismatches["RDKit only"] += 1
        elif actual["forward"] == "-" and model["forward"] != "-":
            mismatches["Lean only"] += 1
        elif actual["forward"] != model["forward"]:
            mismatches["opposite"] += 1
        else:
            mismatches["mixed"] += 1
    print(f"Change on bond reversal agrees for {len(rd)} of {len(rd)} geometries.")
    print(f"All six fields agree in {len(rd) - sum(mismatches.values())} geometries; exceptions {mismatches}.")
    print(f"Independent signed-volume checks of the fresh descriptor: {len(volume)}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lean", type=Path, help="compare with the full BondOrientation.lean TSV")
    args = parser.parse_args()
    if rdkit.__version__ != "2025.09.6":
        raise ValueError("the archived comparison uses RDKit 2025.09.6")
    rows = []
    for family, seed, case in samples():
        compared = [orientations(case, mirror) for mirror in (False, True)]
        (original, axis), (reflected, reflected_axis) = compared
        if axis != reflected_axis:
            raise ValueError("reflection changed the physical axis frame")
        readings = [original, reflected]
        fresh = symmetric_labels(case, axis, readings, fresh=True)
        entered = symmetric_labels(case, axis, readings, fresh=False)
        for mirror, ((f, fs, nf), (r, rs, nr)) in enumerate(readings):
            rows.append((family, seed, mirror, f, r, fs, rs, nf, nr, fresh[mirror], entered[mirror]))
    if len(rows) != 342 or len({row[:3] for row in rows}) != len(rows):
        raise ValueError("expected 168 donor samples plus three alkyl controls, each in two geometries")
    indexed = {row[:3]: row[3:] for row in rows}
    for mirror in [0, 1]:
        for family, seed, seniors in [("endo", 76191, ("8,13", "8,7")), ("octyl", 0, ("24,17", "34,17"))]:
            if indexed[family, seed, mirror] != ("Z", "E", *seniors, "Z", "E", "E" if family == "endo" else "Z",
                                                       "Z" if family == "endo" else "E"):
                raise ValueError(f"directional witness changed: {family} {indexed[family, seed, mirror]}")
        for family, mixed, uniform in [("didecyl-cis", "E", "Z"), ("didecyl-trans", "Z", "E")]:
            forward, reverse, _, _, _, _, fresh, entered = indexed[family, 0, mirror]
            if (forward, reverse, fresh, entered) != (mixed, mixed, uniform, uniform):
                raise ValueError(f"two-ended cancellation control changed for {family}")
    with args.output.open("w", newline="") as out:
        writer = csv.writer(out, delimiter="\t", lineterminator="\n")
        writer.writerow(FIELDS)
        writer.writerows(rows)
    if args.lean is not None:
        compare_lean(rows, args.lean)
    print(f"{len(rows)} paired orientations; {sum(row[3] != row[4] for row in rows)} frozen-frame label changes")


if __name__ == "__main__":
    main()
