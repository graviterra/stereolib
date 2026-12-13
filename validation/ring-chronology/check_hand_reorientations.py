"""Replay separator reflections and compare local hands to RDKit readback."""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations
from math import cos, radians, sin
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_all_view_molecules import HASHES, cip, crystal, glucan
from glucopyranose_tree_cip import descriptors
from hand_reorientations import Reflections, json_safe
from stereo_all_views import cross, dot, sub


def square(fw):
    pairs = set(fw.edges)
    for adj in fw.adj:
        pairs.update(combinations(sorted(i for i, _ in adj), 2))
    return pairs


def lengths(xyz, pairs):
    for i, j in pairs:
        v = sub(xyz[i], xyz[j])
        yield dot(v, v)


def volumes(fw, xyz):
    values = {}
    for i in fw.sites:
        for a, b, c in combinations((sub(xyz[j], xyz[i]) for j, _ in fw.adj[i]), 3):
            d = dot(a, cross(b, c))
            if d:
                values[i] = d
                break
        assert i in values
    return values


def verify(system, indices):
    answer = system.execute(indices)
    fw = system.fw
    pairs = sorted(square(fw) | {tuple(pair) for pair in system.known})
    original = list(lengths(fw.xyz, pairs))
    initial = volumes(fw, fw.xyz)
    xyz = fw.xyz
    scale = 1
    changed = set()
    for row in answer["steps"]:
        cut = set(row["separator"])
        shore = set(row["shore"])
        a = row["axis"]
        assert scale == row["level_denominator"]
        top = row["level_numerator"]
        assert (
            len(cut) <= 3
            and not cut & shore
            and all(dot(xyz[i], a) == top for i in cut)
        )
        assert all(
            i in cut or j in cut or ((i in shore) == (j in shore)) for i, j in pairs
        )
        # Independent coordinates from reflected scalar depths in the common view.
        den = dot(a, a)
        before = xyz
        xyz = []
        for i, x in enumerate(before):
            h = dot(a, x)
            new = 2 * top - h if i in shore else h
            y = tuple(den * x[j] + (new - h) * a[j] for j in range(3))
            assert dot(y, a) == new * den
            assert cross(y, a) == tuple(den * k for k in cross(x, a))
            xyz.append(y)
        scale *= den
        changed.symmetric_difference_update(row["flips"])
        assert list(lengths(xyz, pairs)) == [x * scale**2 for x in original]
        assert volumes(fw, xyz) == {
            i: h * scale**3 * (-1 if i in changed else 1) for i, h in initial.items()
        }
    assert changed == set(indices)
    assert xyz == answer["xyz_numerators"] and scale == answer["denominator"]
    return answer


def tree(name, export):
    from rdkit import Chem

    path, full, _, links, labels, free = glucan(name)
    system = Reflections(full)
    assert all(len(b) == 1 for b in system.blocks)
    mol = Chem.MolFromMolFile(str(path), removeHs=False)
    reference = descriptors(links, [])
    records = []
    steps = {}
    for i, (r, s) in labels.items():
        solution = verify(system, [i])
        moves = solution["steps"]
        assert len(moves) == (1 if (r, s) in free else 2)
        if len(moves) == 2:
            assert cross(moves[0]["axis"], moves[1]["axis"]) != (0, 0, 0)
        scale = solution["denominator"] * 10000
        xyz = [[x / scale for x in p] for p in solution["xyz_numerators"]]
        record, letters = cip(mol, xyz)
        expected = descriptors(links, [(r - 1, s)])
        assert letters == {j: expected[k - 1][c - 1] for j, (k, c) in labels.items()}
        assert [
            j for j, (k, c) in labels.items() if letters[j] != reference[k - 1][c - 1]
        ] == [i]
        tag = f"{r}:C{s}"
        records.append(
            record + f">  <CHANGE>\n{tag}\n\n>  <VIEWS>\n{len(moves)}\n\n$$$$\n"
        )
        steps[tag] = {
            "atom": i,
            "before": reference[r - 1][s - 1],
            "after": letters[i],
            "steps": moves,
        }
    if export:
        (export / (name + "-single-site.sdf")).write_text("".join(records))
        (export / (name + "-plans.json")).write_text(json.dumps(steps, indent=2) + "\n")
    return dict(sorted(Counter(len(t["steps"]) for t in steps.values()).items()))


def host_cartesian(cif):
    """Pinned monoclinic data block I, converted to 1e-9 angstrom ticks."""
    data = dict(crystal(cif))["cyclodextrin-host"]
    beta = radians(110.630)
    a, b, c = 20.8353, 9.93970, 15.2043
    # Fractional coordinates in the original survey use a 10^7 grid.
    data["xyz"] = [
        [
            round(100 * (a * x + c * cos(beta) * z)),
            round(100 * b * y),
            round(100 * c * sin(beta) * z),
        ]
        for x, y, z in data["xyz"]
    ]
    return data


def regressions():
    from random import Random

    rng = Random(77)
    size = 70
    data = {
        "edges": [[i, i + 1] for i in range(size - 1)]
        + [[i, size + i] for i in range(size)],
        "xyz": [[rng.randrange(10**8) for _ in range(3)] for _ in range(2 * size)],
        "known": [[0, 3]],
    }
    system = Reflections(data)
    report = verify(system, list(range(4, size - 1, 2)))
    payload = json.loads(json.dumps(json_safe(report)))
    assert int(payload["denominator"], 16) == report["denominator"]
    assert int(json_safe(-(1 << 15000)), 16) == -(1 << 15000)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cif", type=Path)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    regressions()
    results = {name: tree(name, args.export) for name in HASHES}
    host = host_cartesian(args.cif)
    system = Reflections(host)
    if args.export:
        (args.export / "host-cartesian.json").write_text(
            json.dumps(host, indent=2) + "\n"
        )
    big = max(system.blocks, key=len)
    assert len(big) == 14 and len(system.blocks) == 22
    assert all(system.plan([i]) is None for i in big)
    for indices in system.blocks:
        report = verify(system, indices)
        if indices == big and args.export:
            (args.export / "host-block.json").write_text(
                json.dumps(json_safe(report), indent=2) + "\n"
            )
    print(json.dumps({"trees": results, "host_block": big}, indent=2))
