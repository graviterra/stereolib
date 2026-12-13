"""Build one 48-carbon projected ring for each set of three indexed E/Z words.

The last site is forced to Z by closure. The reader receives only rounded xy
carbon coordinates, a scale and an error in its fixed ring convention.
The optional SDF export uses an independent 3D E/Z assignment for every
possible word, including the separate six-site one-missing-word witness.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from metric_arm_witness import build_rows, certified, drawing, spatial
from polyene_projection import candidates, increments


def mask_of(words):
    return sum(1 << sum((s == "E") << j for j, s in enumerate(w)) for w in words)


def reorient(tables, n):
    """All inverse site permutations and exchanges of the two magnitudes."""

    def items():
        for key, pairs in tables[str(n)].items():
            if pairs is None:
                continue
            for perm in permutations(range(n)):
                moved = [
                    sum(((w >> j) & 1) << i for i, j in enumerate(perm))
                    for w in range(1 << n)
                    if int(key) >> w & 1
                ]
                for f in range(1 << n):
                    mask = sum(1 << (w ^ f) for w in moved)
                    if mask > 255:
                        continue
                    result = []
                    for i, j in enumerate(perm):
                        x, y = pairs[j]
                        result.append(
                            ((x + y) // 2, (-1 if f >> i & 1 else 1) * (x - y) // 2)
                        )
                    yield mask, result

    return dict(items())


def ideal_lifts(coefs):
    result = {}
    for signs in product(((1, 1), (1, -1), (-1, 1), (-1, -1)), repeat=len(coefs)):
        if sum(a * r + b * l for (a, b), (r, l) in zip(coefs, signs, strict=True)):
            continue
        word = "".join("Z" if r == l else "E" for r, l in signs)
        result.setdefault(word, []).append(signs)
    return result


def chemistry(stream, tag, xyz, expected):
    from rdkit import Chem
    from rdkit.Chem import rdCIPLabeler, rdMolTransforms

    graph = Chem.RWMol()
    conf = Chem.Conformer(len(xyz))
    conf.Set3D(True)
    for i, p in enumerate(xyz):
        graph.AddAtom(Chem.Atom(6))
        conf.SetAtomPosition(i, p)
    for i in range(len(xyz)):
        graph.AddBond(
            i,
            (i + 1) % len(xyz),
            Chem.BondType.DOUBLE if i % 12 == 5 else Chem.BondType.SINGLE,
        )
    Chem.SanitizeMol(graph)
    graph.AddConformer(conf)
    params = Chem.MolWriterParams()
    params.includeStereo = False
    params.forceV3000 = True
    params.precision = 12
    text = Chem.MolToMolBlock(graph, params)
    # Deliberately recover from 3D before attaching any reference word.
    mol = Chem.MolFromMolBlock(text, removeHs=False)
    assert mol is not None and mol.GetNumAtoms() == len(xyz)
    for i, point in enumerate(xyz):
        read = mol.GetConformer().GetAtomPosition(i)
        assert max(abs(v - w) for v, w in zip(read, point, strict=True)) < 0.5e-12
    Chem.RemoveStereochemistry(mol)
    Chem.AssignStereochemistryFrom3D(mol)
    rdCIPLabeler.AssignCIPLabels(mol)
    got = []
    for i in range(5, len(xyz), 12):
        b = mol.GetBondBetweenAtoms(i, i + 1)
        phi = abs(
            rdMolTransforms.GetDihedralDeg(mol.GetConformer(), i - 1, i, i + 1, i + 2)
        )
        code = b.GetProp("_CIPCode")
        assert abs(phi - {"Z": 0, "E": 180}[code]) < 1e-8
        got.append(code)
    assert "".join(got) == expected
    stream.write(tag + "-" + expected + text[text.index("\n") :] + "$$$$\n")


def verify(coefs, required, tag, folder=None, stream=None):
    rows = build_rows(coefs)
    projection = drawing(rows)
    expected = ideal_lifts(coefs)
    actual = candidates(projection)
    assert expected == actual and mask_of(actual) == required
    if folder is not None:
        (folder / f"{tag}.json").write_text(
            json.dumps(projection, separators=(",", ":")) + "\n", encoding="ascii"
        )
    for word, options in actual.items():
        xyz = spatial(rows, coefs, options[0])
        if stream is not None:
            chemistry(stream, tag, xyz, word)
    _, drift = increments(projection)
    return len(actual), sum(map(len, actual.values())), drift


def main():
    if not __debug__:
        raise RuntimeError("certificate replay requires assertions")
    from contextlib import nullcontext

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("supports", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--sdf", type=Path)
    args = parser.parse_args()
    tables = json.loads(args.supports.read_text(encoding="ascii"))
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)

    trienes = reorient(tables, 3)
    tetraenes = reorient(tables, 4)
    assert len(trienes) == 200 and set(tetraenes) == set(range(256))
    hexaene = {(1 << 64) - 2: [(2, -1)] * 4 + [(3, -2), (4, 3)]}
    report = {}
    with args.sdf.open("x", encoding="ascii") if args.sdf else nullcontext() as stream:
        for label, catalog in (
            ("native", trienes),
            ("fourth-Z", tetraenes),
            ("one-hole", hexaene),
        ):
            totals = Counter()
            for k, coefs in sorted(catalog.items()):
                words, lifts, drift = verify(
                    coefs, k, f"{label}-{k}", args.export, stream
                )
                totals.update(drawings=1, words=words, signings=lifts)
                totals["max_drift_1e12"] = max(totals["max_drift_1e12"], drift)
            report[label] = dict(totals)
    bounds = [
        certified(n, side, h)[1]
        for n in (3, 4, 6)
        for side in range(2)
        for h in range(-8, 9)
    ]
    correction, move, slope = zip(*bounds, strict=True)
    report["arms"] = {
        "count": len(bounds),
        "max_contraction_plus_correction_ratio_1e9": max(correction),
        "max_move_1e6_A": max(move),
        "min_abs_step_z_1e9": min(slope),
    }
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
