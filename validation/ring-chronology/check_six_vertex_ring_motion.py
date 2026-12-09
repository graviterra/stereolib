"""Independent integer witnesses for every open chamber and every simple coplanarity wall."""

from itertools import combinations, permutations, product
from pathlib import Path
import json, sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from six_vertex_ring_motion import (
    V,
    QUADS,
    uniform_masks,
    gale_catalogue,
    realize,
    orient,
    wall_neighbors,
    component_labels,
    name,
)
from alkene_ring_linking import intersects


def mask_and_zero(points):
    d = [orient([points[j] for j in q]) for q in QUADS]
    return sum(1 << i for i, s in enumerate(d) if s > 0), [
        i for i, s in enumerate(d) if not s
    ]


def all_walls():
    found = set()
    for a, b in combinations(V, 2):
        rest = [j for j in V if j != b]
        for order in permutations(rest[1:]):
            for signs in product((-1, 1), repeat=5):
                z = [(1, 0)] * 6
                for k, (i, s) in enumerate(zip(order, signs), 1):
                    z[i] = (s, k * s)
                z[b] = tuple(s * signs[-1] for s in z[a])
                # Must positively span the plane (closed half-spaces excluded).
                if any(
                    all(z[i][0] * z[j][1] - z[i][1] * z[j][0] >= 0 for j in V)
                    for i in V
                ):
                    continue
                xyz = realize(z)
                m, zero = mask_and_zero(xyz)
                (i,) = zero
                assert set(QUADS[i]) == set(V) - {a, b}
                hits = set()
                q = QUADS[i]
                for j in q[1:]:
                    k, l = (v for v in q if v not in (q[0], j))
                    if intersects(xyz[q[0]], xyz[j], xyz[k], xyz[l]):
                        hits.add(frozenset(((q[0], j), (k, l))))
                assert len(hits) <= 1
                found.add((m, i, next(iter(hits), None)))
    return found


def main():
    masks = uniform_masks()
    assert len(masks) == 3120
    for m, z in gale_catalogue().items():
        assert mask_and_zero(realize(z)) == (m, [])
    expected = {
        (m, i, frozenset(obs) if obs else None)
        for m, ls in wall_neighbors().items()
        for i, w, obs in ls
        if m < w
    }
    actual = all_walls()
    assert actual == expected and len(actual) == 9000
    K = frozenset(combinations(V, 2))
    assert len(set(component_labels(K, frozenset()).values())) == 260
    assert len(set(component_labels(K - {(0, 1)}, frozenset()).values())) == 158
    assert (
        len(
            set(
                component_labels(
                    frozenset(combinations(range(5), 2)), frozenset()
                ).values()
            )
        )
        == 2
    )
    cycle = frozenset(tuple(sorted((i, (i + 1) % 6))) for i in V)
    assert len(set(component_labels(cycle, frozenset()).values())) == 5
    prism = frozenset(
        ((0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3), (1, 4), (2, 5))
    )
    assert len(set(component_labels(prism, frozenset()).values())) == 15

    def record(m, edges):
        return dict(
            vertex=["C"] * 6,
            bonds=[(i, j, "single") for i, j in sorted(edges)],
            xyz=realize(gale_catalogue()[m]),
        )

    def permute(r, p):
        ii = {v: i for i, v in enumerate(p)}
        return {
            **r,
            "vertex": [r["vertex"][j] for j in p],
            "xyz": [r["xyz"][j] for j in p],
            "bonds": [(ii[i], ii[j], b) for i, j, b in r["bonds"]],
        }

    r = record(0, prism)
    assert name(r) == name(permute(r, (5, 1, 4, 2, 0, 3)))
    old = ROOT / "docs/papers/data/short-ring-motion"
    for prefixes in ["edge-marked-hexagon", "geminal-F-Cl-hexagon"]:
        a, b = [json.loads((old / f"{prefixes}-{k}.json").read_text()) for k in "ab"]
        assert name(a) != name(b)
    # Reflection, coplanarity and a doubly constrained cage with an isotope.
    xyz = [
        (4, 0, 0),
        (0, 4, 0),
        (-4, -4, 0),
        (0, 0, 2),
        (0, 0, 4),
        (0, 0, 0),
        (0, 0, 0),
    ]
    # Short carbon-H rays point opposite to the three heavy ligand rays.
    xyz[5] = (0, 0, 3)
    xyz[6] = (0, 0, 5)
    r = dict(
        vertex=["C", "C", "C", "13C", "C", "H", "H"],
        xyz=xyz,
        bonds=[(i, h, "1") for i in range(3) for h in (3, 4)]
        + [(3, 5, "1"), (4, 6, "1")],
        tetrahedral_centers=[3, 4],
    )
    s = {**r, "xyz": xyz[:3] + [xyz[4], xyz[3], xyz[6], xyz[5]]}
    assert name(r) != name(s)
    assert name({**r, "tetrahedral_centers": [3]}) == name(
        {**s, "tetrahedral_centers": [3]}
    )
    # Same isotope-marked diffraction coordinates, four bond file orders.
    # We explicitly select the orientation of the four ligand positions.
    from rdkit import Chem

    keys = []
    for path in sorted(
        (ROOT / "docs/papers/data/bridgehead-geometry").glob("propellane-order-*.sdf")
    ):
        mol = Chem.SDMolSupplier(str(path), removeHs=False)[0]
        r = dict(
            vertex=[f"{a.GetSymbol()}/{a.GetIsotope()}" for a in mol.GetAtoms()],
            bonds=[
                (b.GetBeginAtomIdx(), b.GetEndAtomIdx(), "single")
                for b in mol.GetBonds()
            ],
            xyz=[
                [round(float(x) * 10000) for x in pt]
                for pt in mol.GetConformer().GetPositions()
            ],
            ligand_simplex_centers=[1, 4],
        )
        k = name(r)
        assert name({**r, "xyz": [[x, y, -z] for x, y, z in r["xyz"]]}) == k
        keys.append(k)
        try:
            name({**r, "tetrahedral_centers": [1, 4]})
        except ValueError as e:
            assert "tetrahedral frame" in str(e)
        else:
            raise AssertionError("accepted inverted centres as strict interiors")
    assert len(keys) == 4 and all(k == keys[0] for k in keys)
    print(
        "Four bond orders give one self-mirror ligand-simplex name; their strict-interior interpretation is refused."
    )
    print(
        "3,120 integer open realizations and 9,000 wall realizations verified; all wall diagonals checked by segment intersection. K6 260, K6 minus one bond 158, prism 15, cycle 5. Coupled BCP and hexagon controls pass."
    )


if __name__ == "__main__":
    main()
