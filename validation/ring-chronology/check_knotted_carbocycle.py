"""Replay the exact carbon-skeleton isotopies and the two oriented M11 counts."""

import argparse
import gzip
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

import numpy as np
from rdkit import Chem
from rdkit.Chem import AllChem, rdDetermineBonds, rdMolDescriptors

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from check_whitehead_cleavage_embedding import verify
from knot_meridian_colourings import count_meridian_colourings
from knotted_carbocycle import carbon_ring, grid
from ring_link_diagram import exact_diagram

DATA = ROOT / "docs/papers/data/knotted-carbocycle"
N = 212
RING_EDGES = {(i, (i + 1) % N) for i in range(N)}


def read(name):
    lines = (DATA / name).read_text().splitlines()
    symbols = [r.split()[0] for r in lines[2:]]
    assert symbols == ["C"] * N + ["H"] * (0 if name == "grid.xyz" else 2 * N)
    assert int(lines[0]) == len(symbols)
    points = [tuple(map(Fraction, r.split()[1:])) for r in lines[2 : 2 + N]]
    den = lcm(*(v.denominator for row in points for v in row))
    return den, [tuple(int(v * den) for v in row) for row in points]


def interval(a, b):
    da, p = read(a)
    db, q = read(b)

    def mul(k, coords):
        return [tuple(k * v for v in row) for row in coords]

    d = lcm(da, db)
    assert verify(mul(d // da, p), mul(d // db, q), RING_EDGES) == N * (N - 1) // 2


def geometry(name):
    x = Chem.MolFromXYZFile(str(DATA / name))
    rdDetermineBonds.DetermineConnectivity(x)
    n = len(x.GetAtoms())
    graph = {
        tuple(sorted((b.GetBeginAtomIdx(), b.GetEndAtomIdx()))) for b in x.GetBonds()
    }
    expected = {tuple(sorted((i, j))) for i, j in RING_EDGES}
    assert n == 3 * N and len(graph) == 3 * N
    assert {e for e in graph if e[1] < N} == expected
    assert all(
        a.GetDegree() == (4 if a.GetAtomicNum() == 6 else 1) for a in x.GetAtoms()
    )
    if name == "mmff0.xyz":
        Chem.SanitizeMol(x)
        props = AllChem.MMFFGetMoleculeProperties(x)
        free = AllChem.MMFFGetMoleculeForceField(x, props)
        assert abs(free.CalcEnergy() - (-27.98672849)) < 1e-6
        assert max(map(abs, free.CalcGrad())) < 1e-4
    return graph


def counts(name):
    _, p = read(name)
    (row,) = exact_diagram(p, [list(range(N))], (1, 2, 199))
    result = tuple(count_meridian_colourings(events) for events in (row, row[::-1]))
    assert result == (23, 1)
    print(
        name,
        len(row) // 2,
        "crossings, M11 in increasing/decreasing atom order",
        result,
    )


def atlas(name):
    from oriented_knot_name import catalogue_match
    from single_ring_name import from_events

    _, xyz = read(name)
    for points, expected in [
        (xyz, ("8_17/atlas", "8_17/reverse")),
        ([(x, y, -z) for x, y, z in xyz], ("8_17/reverse", "8_17/atlas")),
    ]:
        (row,) = exact_diagram(points, [list(range(N))], (1, 2, 199))
        assert (
            tuple(catalogue_match(from_events(w)) for w in (row, row[::-1])) == expected
        )
        print(name, len(row) // 2, "crossings, oriented Reidemeister matches", expected)


def chemical_names(filename):
    """The general namer chooses an orientation from the isotope graph on its own."""
    from single_ring_name import name, sdf_record

    m = carbon_ring(N)
    xyz = Chem.MolFromXYZFile(str(DATA / filename)).GetConformer().GetPositions()[:N]
    keys = {}
    for reflect, swap in ((False, False), (False, True), (True, False), (True, True)):
        g = Chem.Mol(m)
        for i in [0, N - 1, N - 3] if swap else [0, 1, 3]:
            g.GetAtomWithIdx(i).SetIsotope(13)
        conf = Chem.Conformer(N)
        for i, (x, y, z) in enumerate(xyz):
            conf.SetAtomPosition(i, (x, y, -z if reflect else z))
        g.AddConformer(conf)
        keys[reflect, swap] = name(sdf_record(g))
    assert (
        keys[False, False] == keys[True, True] != keys[False, True] == keys[True, False]
    )
    assert keys[False, False]["oriented_knot"] == "8_17/atlas"
    assert keys[False, True]["oriented_knot"] == "8_17/reverse"
    print(
        filename,
        "generic local/global name selects opposite orientations for the two isotope patterns",
    )


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument(
        "--atlas",
        action="store_true",
        help="also replay proper oriented Reidemeister matches to both Knot Atlas directions (Regina and pynauty)",
    )
    args = ap.parse_args()
    den, q = read("grid.xyz")
    assert np.array_equal(np.round(grid(), 9), np.array(q) / den)
    interval("grid.xyz", "mmff4.xyz")
    interval("mmff4.xyz", "mmff0.xyz")
    geometry("mmff0.xyz")
    interval("mmff0.xyz", "xtbopt.xyz")
    graph = geometry("xtbopt.xyz")
    wbo = [r.split() for r in (DATA / "wbo").read_text().splitlines()]
    assert {
        tuple(sorted((int(a) - 1, int(b) - 1)))
        for a, b, order in wbo
        if float(order) > 0.3
    } == graph
    with gzip.open(DATA / "opt.log.gz", "rt") as f:
        log = f.read()
    assert (
        "GEOMETRY OPTIMIZATION CONVERGED AFTER 96 CYCLES" in log
        and "normal termination of xtb" in log
    )
    assert "-670.884874111248 Eh" in log
    xyz = (
        Chem.MolFromXYZFile(str(DATA / "xtbopt.xyz")).GetConformer().GetPositions()[:N]
    )
    for tag, marks in [
        ("unlabelled", []),
        ("forward-13C", [0, 1, 3]),
        ("reverse-13C", [0, N - 3, N - 1]),
    ]:
        g = next(iter(Chem.SDMolSupplier(str(DATA / (tag + ".sdf")), removeHs=False)))
        assert g.GetNumAtoms() == g.GetNumBonds() == N
        assert [a.GetIdx() for a in g.GetAtoms() if a.GetIsotope() == 13] == marks
        assert np.max(abs(g.GetConformer().GetPositions() - xyz)) < 0.000050001
        if args.atlas and marks:
            from single_ring_name import name as joint_name
            from single_ring_name import sdf_record

            assert joint_name(sdf_record(g))["oriented_knot"] == (
                "8_17/atlas" if tag == "forward-13C" else "8_17/reverse"
            )
    for name in ("grid.xyz", "mmff0.xyz", "xtbopt.xyz"):
        counts(name)
        if args.atlas:
            atlas(name)
            if name != "grid.xyz":
                chemical_names(name)
    m = carbon_ring(N)
    assert rdMolDescriptors.CalcMolFormula(m) == "C212H424"

    def isotope_key(ids):
        g = Chem.Mol(m)
        for i in ids:
            g.GetAtomWithIdx(i).SetIsotope(13)
        return Chem.MolToInchi(g)

    assert (
        isotope_key([0, 1, 3]) == isotope_key([0, N - 1, N - 3]) != Chem.MolToInchi(m)
    )
    # Ordered versus unoriented cyclic gap records. Rotations preserve the oriented
    # isotope-decorated knot, whereas the unequal M11 counts exclude reversal.
    unordered, oriented = set(), set()
    for a in range(1, N - 1):
        for b in range(1, N - a):
            c = N - a - b
            unordered.add(tuple(sorted((a, b, c))))
            oriented.add(min((a, b, c), (b, c, a), (c, a, b)))
    assert len(unordered) == 3745 and len(oriented) == 7385
    assert sum(len(set(gaps)) == 3 for gaps in unordered) == 3640
    print(
        "22,366 exact carbon bond-pair checks per path; isotope-free ring; reversed isotope markings give identical Standard InChI."
    )


if __name__ == "__main__":
    main()
