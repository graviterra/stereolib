"""Reconstruct a sharp four-pose mean on the all-E, zero-drift C24 model."""
import argparse
import io
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from rdkit import Chem

from check_polyene_spacer_depth import OUTPUT, UNIT, lifts, projection, read_pose, scaffold, untagged_sdf

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_depth_mixtures import decompose


TARGET = (0, Fraction(1, 3), Fraction(2, 5), Fraction(-1, 4))
MIXTURE = {
    (0, -1, 0, -1): Fraction(1, 3),
    (0, 1, 0, -1): Fraction(7, 24),
    (0, 1, 0, 1): Fraction(7, 40),
    (0, 1, 2, 1): Fraction(1, 5),
}


def signed_volume(a, b, c, d):
    # Vertex zero is anchored, so the remaining three coordinates suffice.
    x, y, z = [tuple(p[i] - a[i] for i in (1, 2, 3)) for p in (b, c, d)]
    return sum(x[i] * (y[(i+1) % 3] * z[(i+2) % 3] - y[(i+2) % 3] * z[(i+1) % 3])
               for i in range(3))


def on_line(a, b, point):
    return all((point[i]-a[i]) * (b[j]-a[j]) == (point[j]-a[j]) * (b[i]-a[i])
               for i, j in combinations((1, 2, 3), 2))


def check(export):
    mol, xy = scaffold(), projection()
    records = {}
    all_junctions = set()
    for levels in lifts(0):
        ports = levels[::6]
        assert all(x % 4 == 0 for x in ports)
        all_junctions.add(tuple(x // 4 for x in ports))
        if any(abs(ports[i] - ports[i-1]) != 4 for i in range(4)):
            continue
        word = tuple(x // 4 for x in ports)
        if word not in records:
            text = untagged_sdf(mol, xy, levels)
            assert read_pose(text, xy, 0)[0] == "EEEE"
            records[word] = text.removesuffix("$$$$\n")
    assert len(records) == 6 and set(MIXTURE) <= records.keys()
    assert all(signed_volume(*triple, TARGET) != 0 for triple in combinations(records, 3))
    assert len(all_junctions) == 19
    assert all(not on_line(a, b, TARGET) for a, b in combinations(all_junctions, 2))
    planes = [(a, b, c) for a, b, c in combinations(all_junctions, 3) if not on_line(a, b, c)]
    assert len(planes) == 948 and all(signed_volume(*t, TARGET) for t in planes)
    model = {"step": 2, "residues": [0, 1, 0, 1], "means": [str(x) for x in TARGET],
             "anchors": [[0, 0]], "edges": [[i, (i+1) % 4, -1, 1] for i in range(4)]}
    calculated = decompose(model)["mixture"]
    assert {tuple(row["heights"]): Fraction(row["weight"]) for row in calculated} == MIXTURE
    path = OUTPUT / "four-pose-mean.sdf"
    if export:
        path.write_text("".join(records[row] + f">  <Model_weight>\n{weight}\n\n$$$$\n"
                                for row, weight in MIXTURE.items()))
    mixture = {}
    for block in path.read_text().split("$$$$\n"):
        if not block:
            continue
        text = block + "$$$$\n"
        assert read_pose(text, xy, 0)[0] == "EEEE"
        item, = Chem.ForwardSDMolSupplier(io.BytesIO(text.encode()), removeHs=False)
        conf = item.GetConformer()
        zs = [conf.GetAtomPosition(i).z / (4 * UNIT) for i in range(0, 24, 6)]
        row = tuple(round(z) for z in zs)
        assert all(abs(z-k) < 1e-6 for z, k in zip(zs, row, strict=True))
        assert row not in mixture
        mixture[row] = Fraction(item.GetProp("Model_weight"))
    assert mixture == MIXTURE and sum(mixture.values()) == 1
    assert tuple(sum(weight * row[i] for row, weight in mixture.items()) for i in range(4)) == TARGET
    print("Four coordinate-read EEEE poses realize (0, 1/3, 2/5, -1/4). "
          "All 948 noncollinear triples and all 171 pair lines among the 19 zero-drift "
          "junction tuples exclude the target, even when E/Z is free.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", action="store_true")
    check(parser.parse_args().export)
