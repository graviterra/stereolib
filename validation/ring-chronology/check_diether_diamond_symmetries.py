"""Exact embedded paths to orthogonal diamonds realizing the allowed spatial symmetries."""

import gzip
from fractions import Fraction
from itertools import combinations
from math import lcm

from alkene_link_mirror_path import cross, dot, separate_incident, separate_nonincident
from check_diether_end_exchange import certificate, grid
from check_diether_peripheral_group import arcs, diagram
from check_diether_stereo_orbits import HUBS, PACKET, constitutional, edges
from rdkit import Chem


def diamonds():
    # Subdivide planar diamonds of semiaxes 7 and 3. All three main coordinate
    # axes pass through opposite diamond vertices. Two radial bridges join
    # successive rings at their short and long vertex on -y and -z.
    corners = ((7, 0, 0), (0, 3, 0), (-7, 0, 0), (0, -3, 0))
    vertices = []
    for j in range(3):
        counts = (4, 4, 10, 6) if j == 1 else (6, 6, 6, 6)
        points = []
        for i, n in enumerate(counts):
            for k in range(n):
                points.append(
                    tuple(
                        Fraction((n - k) * a + k * b, n)
                        for a, b in zip(corners[i], corners[(i + 1) % 4], strict=True)
                    )
                )
        if j == 2:
            points = points[4:] + points[:4]
        vertices.extend(p[-j:] + p[:-j] if j else p for p in points)
    assert tuple(vertices[i] for i in HUBS) == (
        (0, -3, 0),
        (0, -7, 0),
        (0, 0, -3),
        (0, 0, -7),
    )
    return vertices


def verify_path(a, b, bonds):
    leaves = 0
    for e, f in combinations(bonds, 2):
        common = set(e) & set(f)
        if common:
            (h,) = common
            ids = (h, next(i for i in e if i != h), next(i for i in f if i != h))
            test = separate_incident
        else:
            ids = e + f
            test = separate_nonincident
        leaves += certificate([a[i] for i in ids], [b[i] for i in ids], test)
    return leaves


def link_certificate(m, tag):
    g = constitutional(m)
    target = diamonds()
    src = grid(g, range(72))
    den = lcm(10**6, *(v.denominator for row in target for v in row))
    a = [[v * (den // 10**6) for v in row] for row in src]
    b = [[int(v * den) for v in row] for row in target]
    bonds = edges(g)
    assert len(bonds) == 74
    cert = verify_path(a, b, bonds)
    # On all six axis rays the diamond-to-diamond radial exchange sends
    # r to 21/r. Away from those rays its positive factor depends on the
    # direction, while its angular action stays A. See the report.
    sign = 1 if tag == "negative" else -1

    def axis(v):
        return sign * v[0], v[2], v[1]

    (aut,) = (
        p
        for p in g.GetSubstructMatches(g, uniquify=False, useChirality=False)
        if p[18] == 56
    )
    for h in HUBS:
        v = target[h]
        assert tuple(Fraction(21) * k / dot(v, v) for k in axis(v)) == target[aut[h]]
    for row in arcs(g):
        if len(row) == 2:
            continue
        dest = tuple(aut[i] for i in row)
        # On each ring F acts on its angular parameter by A. Verify its
        # sense of travel against the labelled map on the oriented arc.
        p, q = (axis(target[i]) for i in row[:2])
        u, v = (target[i] for i in dest[:2])
        assert dot(cross(p, q), cross(u, v)) > 0
    # At every common ray of a pair of planes there are exactly two radial
    # intersection points. Confirm F sends their order and identities to
    # the destination diamonds, including both endpoints of the bridges.
    for i in range(3):
        for sg in (-1, 1):
            hits = [
                (j // 24, p)
                for j, p in enumerate(target)
                if sg * p[i] > 0 and all(not p[k] for k in range(3) if i != k)
            ]
            assert sorted(abs(p[i]) for _, p in hits) == [3, 7]
            for j, p in hits:
                im = tuple(Fraction(21) * v / dot(p, p) for v in axis(p))
                assert im in target[(2 - j) * 24 : (3 - j) * 24]
    print(
        f"{tag}: direct isotopy certified for 2,701 heavy-bond pairs ({cert} terminal intervals); diamond end exchange has ambient orientation {sign:+d}."
    )


def main():
    seen = set()
    with gzip.open(PACKET, "rb") as f:
        for m in Chem.ForwardSDMolSupplier(f, removeHs=False):
            if m.GetProp("OrderedCIP") != "RRRR":
                continue
            tag = m.GetProp("ParentState")
            assert tag not in seen
            seen.add(tag)
            if tag == "unlink":
                g = constitutional(m)
                n, rel, starts = diagram(grid(g, range(72)), arcs(g), (-1, -1, 1))
                assert n == 6 and len(rel) == 4 and len(starts) == 6
                print(
                    "unlink: regular crossing-free projection along (-1,-1,1); flattening fixes the entire labelled drawing under reflection."
                )
            else:
                link_certificate(m, tag)
    assert seen == {"positive", "negative", "unlink"}


if __name__ == "__main__":
    main()
