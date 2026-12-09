"""Census of labelled and unnumbered strict C6H6 triangular-prism frameworks."""

import argparse, json, sys
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from six_vertex_ring_motion import (
    V,
    QUADS,
    IDX,
    minor,
    component_labels,
    gale_catalogue,
    realize,
    name,
)
from alkene_ring_linking import embedded
from rdkit import Chem
from rdkit.Chem import AllChem

E = frozenset(((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5)))
OUT = ROOT / "docs/papers/data/six-vertex-motion/prismane-classes.json"
ADJ = [[i if j == h else j for i, j in sorted(E) if h in (i, j)] for h in V]


def record(xyz):
    bonds = [(*pair, "single") for pair in sorted(E)] + [
        (i, i + 6, "single") for i in V
    ]
    n = 32
    # Shorten terminal hydrogen rays until no nonincident bond meets them.
    while True:
        heavy = [tuple(n * v for v in p) for p in xyz]
        hyd = [
            tuple(
                heavy[h][k] - sum(xyz[j][k] - xyz[h][k] for j in ADJ[h])
                for k in range(3)
            )
            for h in V
        ]
        try:
            embedded(heavy + hyd, [(i, j) for i, j, _ in bonds])
        except ValueError:
            n *= 2
            continue
        return dict(
            vertex=["C"] * 6 + ["H"] * 6,
            bonds=bonds,
            xyz=heavy + hyd,
            tetrahedral_centers=list(V),
        )


def key(r):
    return json.dumps(name(r), separators=(",", ":"))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write", action="store_true")
    args = p.parse_args()
    frozen = frozenset(IDX[tuple(sorted([h, *ADJ[h]]))] for h in V)
    labs = component_labels(E, frozen)
    aut = [
        p
        for p in permutations(V)
        if frozenset(tuple(sorted((p[i], p[j]))) for i, j in E) == E
    ]
    orb = {}
    for m in sorted(set(labs.values())):
        if m in orb:
            continue
        o = {
            labs[
                sum(
                    1 << i
                    for i, q in enumerate(QUADS)
                    if minor(m, tuple(p[j] for j in q)) > 0
                )
            ]
            for p in aut
        }
        orb.update((i, min(o)) for i in o)
    rs = sorted(set(orb.values()))
    assert len(aut) == 12 and len(orb) == 308 and len(rs) == 39
    assert len({m & sum(1 << k for k in frozen) for m in labs}) == 64
    rows = []
    for m in rs:
        r = record(realize(gale_catalogue()[m]))
        rows.append(
            dict(
                representative=m, mirror_representative=orb[labs[m ^ 32767]], geometry=r
            )
        )
    # Canonical molecular names (including all six explicit H and all parities)
    # use a different core order than the census, so match partitions, not integers.
    # One input has fully symmetric constitution; compute 39 names independently.
    keys = {row["representative"]: key(row["geometry"]) for row in rows}
    assert len(set(keys.values())) == 39
    for row in rows:
        r = row["geometry"]
        k = key({**r, "xyz": [[-x, y, z] for x, y, z in r["xyz"]]})
        assert k == keys[row["mirror_representative"]]
    assert sum(r["representative"] == r["mirror_representative"] for r in rows) == 5
    # Conventional idealized triangular prism is a self-mirror control.
    ideal = record(
        [(0, 0, -1), (3, 0, -1), (0, 3, -1), (0, 0, 1), (3, 0, 1), (0, 3, 1)]
    )
    ringkey = key(ideal)
    assert ringkey in {
        keys[r["representative"]]
        for r in rows
        if r["representative"] == r["mirror_representative"]
    }
    # Optimized control with ordinary molecular lengths.
    m = Chem.RWMol()
    for i in V:
        m.AddAtom(Chem.Atom(6))
    for i, j in sorted(E):
        m.AddBond(i, j, Chem.BondType.SINGLE)
    m = m.GetMol()
    Chem.SanitizeMol(m)
    m = Chem.AddHs(m)
    p3 = AllChem.ETKDGv3()
    p3.randomSeed = 2705
    assert (
        AllChem.EmbedMolecule(m, p3) == 0
        and AllChem.MMFFOptimizeMolecule(m, maxIters=2000) == 0
    )
    coords = [[round(x * 10000) for x in v] for v in m.GetConformer().GetPositions()]
    assert key({**ideal, "xyz": coords}) == ringkey
    payload = (
        json.dumps(
            dict(schema="prismane-motion-census-1", rows=rows), separators=(",", ":")
        )
        + "\n"
    )
    if args.write:
        OUT.write_text(payload)
    else:
        assert OUT.read_text() == payload
    print(
        "308 labelled strict frameworks; 39 after molecular equivalence: 5 self-mirror, 17 mirror pairs. All 39 full explicit-H codes and their mirrors checked. MMFF94 prismane matches the ordinary achiral prism."
    )


if __name__ == "__main__":
    main()
