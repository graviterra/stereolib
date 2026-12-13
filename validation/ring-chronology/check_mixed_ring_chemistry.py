"""Check stereo readings in 3D from V3000 coordinate round trips.

RDKit reads tetrahedral centres and individual double bonds. Read the
terminal dihedrals of longer runs separately. Emit explicit-H graphs
with one coordinate-derived frame at a time for the Centres 1.0 adapter.
No descriptor strings are supplied at assignment time.
"""

import argparse
import json
from collections import Counter
from pathlib import Path

import numpy as np
from check_mixed_ring_words import (
    MIXED,
    design,
    mirror,
    musical_tables,
    render,
    signings,
)
from mixed_ring_projection import backbone
from rdkit import Chem
from rdkit.Chem import rdCIPLabeler, rdMolTransforms


def round_trip(xyz, bonds):
    m = Chem.RWMol()
    conf = Chem.Conformer(len(xyz))
    conf.Set3D(True)
    for i, pt in enumerate(xyz):
        m.AddAtom(Chem.Atom(6))
        conf.SetAtomPosition(i, pt)
    for i, j, k in bonds:
        m.AddBond(i, j, Chem.BondType(k))
    Chem.SanitizeMol(m)
    m.AddConformer(conf)
    params = Chem.MolWriterParams()
    params.includeStereo = False
    params.forceV3000 = True
    params.precision = 12
    text = Chem.MolToMolBlock(m, params)
    mol = Chem.MolFromMolBlock(text, removeHs=False)
    assert mol is not None and mol.GetNumAtoms() == len(xyz)
    error = np.abs(mol.GetConformer().GetPositions() - xyz)
    assert np.all(error <= 0.5e-12 + 2 * np.spacing(np.abs(xyz)))
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    return mol, text


def frame(mh, graph, low, high, phi):
    near, far = graph.ring[low], graph.ring[high]
    u, v = graph.ring[low - 1], graph.ring[high + 1]
    mid = (low + high) // 2
    focus = graph.ring[mid]
    if (high - low) % 2:
        bond = mh.GetBondBetweenAtoms(focus, graph.ring[mid + 1]).GetIdx()
        return f"X {near} {far} {u} {v} {bond} {2 if abs(phi) < 90 else 1}"
    a, b = [
        next(
            x.GetIdx()
            for x in mh.GetAtomWithIdx(k).GetNeighbors()
            if x.GetAtomicNum() == 1
        )
        for k in [near, far]
    ]
    pts = mh.GetConformer().GetPositions()
    vol = np.linalg.det(pts[[u, a, v]] - pts[b])
    assert abs(vol) > 1
    return f"Y {focus} {near} {far} {u} {a} {v} {b} {2 if vol < 0 else 1}"


def check_case(data, folder, tag, answers, switch=None, table=None):
    parts, weights = design(data, switch=switch, table=table)
    if table is not None:
        data = data[table]
    ex = render(parts, weights)
    d = ex.drawing
    graph = backbone(len(d["xy"]), d["bonds"])
    words = []
    with (folder / (tag + ".sdf")).open("w") as out:
        for rank, signs in enumerate(signings([(v, v) for v in weights], 0)):
            m, text = round_trip(ex.coordinates(signs), d["bonds"])
            letters = [
                m.GetAtomWithIdx(graph.ring[i]).GetProp("_CIPCode")
                for i, _, _ in graph.hands
            ]
            if tag == "mixed":
                mh = Chem.AddHs(m, addCoords=True)
                lines = [f"A {a.GetAtomicNum()} 0" for a in mh.GetAtoms()]
                for b in mh.GetBonds():
                    lines.append(
                        f"B {b.GetBeginAtomIdx()} {b.GetEndAtomIdx()} {int(b.GetBondTypeAsDouble())}"
                    )
            for low, high in graph.cores:
                k = high - low
                a, b = graph.ring[low], graph.ring[high]
                phi = rdMolTransforms.GetDihedralDeg(
                    m.GetConformer(), graph.ring[low - 1], a, b, graph.ring[high + 1]
                )
                target = min(
                    (-180, 0, 180) if k % 2 else (-90, 90), key=lambda x: abs(phi - x)
                )
                assert abs(phi - target) < 1e-6
                letter = {-180: "E", 180: "E", 0: "Z", 90: "P", -90: "M"}[target]
                if k == 1:
                    assert m.GetBondBetweenAtoms(a, b).GetProp("_CIPCode") == letter
                letters.append(letter)
                if tag == "mixed":
                    name = f"chem-{rank}-{k}.graph"
                    info = frame(mh, graph, low, high, phi)
                    (folder / "centres" / name).write_text(
                        "\n".join([*lines, info]) + "\n"
                    )
                    answers.extend(f"{name} {i} {letter}\n" for i in range(2))
            word = "".join(letters)
            words.append(word)
            out.write(text + ">  <READING>\n" + word + "\n\n$$$$\n")
    assert Counter(words) == Counter(data["words"]), (tag, words)
    return {"carbons": len(d["xy"]), "words": words}


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    folder = parser.parse_args().output
    (folder / "centres").mkdir(parents=True, exist_ok=False)
    expected = []
    rows = ["RZMZ", "RZME", "RZPZ", "RZPE", "REMZ", "REME", "REPZ", "REPE"]
    many = "RSR" + "ZMEP" * 4
    series = {"centres": 3, "cores": list(range(1, 17)), "words": [many, mirror(many)]}
    cube = {"centres": 1, "cores": [1, 2, 3], "words": rows + list(map(mirror, rows))}
    table = {
        tag: check_case(data, folder, tag, expected, switch)
        for tag, data, switch in [
            ("mixed", MIXED, None),
            ("full", cube, 1),
            ("series", series, None),
        ]
    }
    music = musical_tables()
    for i in range(len(music)):
        tag = f"music-{i}"
        table[tag] = check_case(music, folder, tag, expected, table=i)
    (folder / "expected.txt").write_text("".join(expected))
    print(json.dumps(table, indent=2))


if __name__ == "__main__":
    main()
