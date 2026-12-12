"""Replay registered alternatives stored in one RDKit JSON molecular coordinate record."""
import argparse
import json
from collections import Counter
from io import BytesIO
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

from check_projected_alkene_network import (
    DOUBLE_STARTS,
    H,
    check_triene,
    triene_graph,
    triene_projection,
)
from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

ROOT = Path(__file__).resolve().parents[2] / "docs/papers/data"
RECORD = ROOT / "triene-coordinate-record/registered-poses.json"
SOURCE = ROOT / "triene-coordinate-record/triene.sdf"


def coordinates(conf):
    assert conf.Is3D() and conf.GetNumAtoms() == 12
    # The source V2000 records store four decimal places in angstroms.
    return tuple(tuple(round(v, 4) for v in conf.GetAtomPosition(i)) for i in range(12))


def source_coordinates():
    if SOURCE.exists():
        data = SOURCE.read_bytes()
    else:
        with TemporaryDirectory() as directory:
            sdf = Path(directory) / "triene.sdf"
            check_triene(sdf)
            data = sdf.read_bytes()
    return [coordinates(m.GetConformer()) for m in Chem.ForwardSDMolSupplier(BytesIO(data))]


def encode(rows):
    # A fresh unassigned constitution prevents any one pose from supplying
    # a global stereochemical annotation or a molecule-level SD property.
    carrier = triene_graph()
    for row in rows:
        frame = Chem.Conformer(len(row))
        frame.Set3D(True)
        for i, point in enumerate(row):
            frame.SetAtomPosition(i, point)
        carrier.AddConformer(frame, assignId=True)
    return Chem.MolToJSON(carrier) + "\n"


def decode(payload):
    doc = json.loads(payload)
    wire, = doc["molecules"]
    assert not ({"properties", "name"} & wire.keys())
    assert all(doc["defaults"][kind]["stereo"] == "unspecified" for kind in ("atom", "bond"))
    assert all(set(frame) == {"dim", "coords"} for frame in wire["conformers"])
    assert all("stereo" not in obj for obj in wire["atoms"] + wire["bonds"])
    for ext in wire.get("extensions", []):
        assert set(ext) <= {"name", "formatVersion", "toolkitVersion", "atomRings"}
        assert ext["name"] == "rdkitRepresentation"
    mol, = Chem.JSONToMols(payload)
    assert Chem.MolToSmiles(mol) == Chem.MolToSmiles(triene_graph())
    result = {}
    for conf in mol.GetConformers():
        points = coordinates(conf)
        assert points not in result
        one = Chem.Mol(mol)
        one.RemoveAllConformers()
        one.AddConformer(conf, assignId=True)
        Chem.RemoveStereochemistry(one)
        Chem.AssignStereochemistryFrom3D(one, confId=0)
        rdCIPLabeler.AssignCIPLabels(one)
        result[points] = "".join(one.GetBondBetweenAtoms(i, i+1).GetProp("_CIPCode")
                                 for i in DOUBLE_STARTS)
    return result


def signs(points):
    xy = triene_projection()
    heights = []
    for (x, y, z), (px, py) in zip(points, xy, strict=True):
        level = round(z / H)
        assert max(abs(x - px), abs(y - py), abs(z - level * H)) < 0.000051
        heights.append(level)
    assert heights[0] == 0
    steps = tuple(heights[(i+1) % 12] - h for i, h in enumerate(heights))
    assert steps[1::2] == (0,) * 6 and all(abs(s) == 1 for s in steps[::2])
    return steps[::2]


def test_reports(decoded):
    # Independent ring closure and planar-alkene geometry on the fixed projection.
    truth = {s: "".join("E" if a == b else "Z" for a, b in zip(s[::2], s[1::2]))
             for s in product((-1, 1), repeat=6) if sum(s) == 0}
    observed = {signs(points): word for points, word in decoded.items()}
    assert len(decoded) == len(observed) == 20 and observed == truth
    def support(table, pattern):
        return {word for steps, word in table.items()
                if all(p == 0 or p == s for p, s in zip(pattern, steps, strict=True))}

    for pattern in product((-1, 0, 1), repeat=6):
        measured = set()
        for points, word in decoded.items():
            if all(direction * (points[2*j+1][2] - points[2*j][2]) > 0
                   for j, direction in enumerate(pattern) if direction):
                measured.add(word)
        assert measured == support(truth, pattern)

    # Each question fixes one shoulder at every alkene. Within a word its
    # three answers determine all six steps and hence a unique anchored pose.
    isolated = set()
    for three in product((-1, 1), repeat=3):
        selected = [(points, word) for points, word in decoded.items()
                    if all((points[i+1][2] - points[i][2]) * direction > 0
                           for i, direction in zip((0, 4, 8), three, strict=True))]
        assert len({word for _, word in selected}) == len(selected)
        isolated.update(points for points, _ in selected)
    assert isolated == set(decoded)

    for steps, word in observed.items():
        assert observed[tuple(-step for step in steps)] == word

    # Opposite first shoulder readings give identical word sets. The very
    # same later reading on shoulder two distinguishes those two records.
    even = {"ZZZ", "EEZ", "EZE", "ZEE"}
    for a, expected in ((-1, {"EEZ", "EZE"}), (1, {"ZZZ", "ZEE"})):
        alternative = encode([points for points in decoded if signs(points)[0] == a])
        subset = [(signs(points), w) for points, w in decode(alternative).items()]
        assert len(subset) == 10 and {w for _, w in subset} == even
        assert {w for s, w in subset if s[1] == -1} == expected
    assert Counter(observed.values()) == {"ZZZ": 8, "EEZ": 4, "EZE": 4, "ZEE": 4}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=Path, help="write and verify a fresh record")
    path = parser.parse_args().write
    source = source_coordinates()
    if path is None and not RECORD.exists():
        parser.error(f"Generate the coordinate record with --write {RECORD}")
    payload = encode(source) if path else RECORD.read_text()
    decoded = decode(payload)
    assert set(decoded) == set(source) and len(source) == len(decoded)
    test_reports(decoded)
    assert decode(encode(list(reversed(source)))) == decoded
    if path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(payload)
        assert decode(path.read_text()) == decoded
    print(f"RDKit {rdBase.rdkitVersion}: one molecule, 20 registered coordinate arrays, "
          "four even words, 729 joint shoulder patterns, eight separating questions. Reversing pose order preserves every answer.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to validate the coordinate record.")
    main()
