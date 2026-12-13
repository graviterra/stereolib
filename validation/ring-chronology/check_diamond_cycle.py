"""Integer certificates for the periodic geometry, its action and minimum rings.

Use no stereochemistry engine. Squared bond length is three. A rotating
arm and an atom outside its block may approach one another, so use their
minimum over the entire circle, even between the recorded third-turns.
"""

import sys
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from diamond_cycle import construct, turn
from ring_span import complete


def d2(x, y):
    return sum((i - j) ** 2 for i, j in zip(x, y, strict=True))


def cylinder(x):
    height = sum(x)
    return height, 3 * sum(i * i for i in x) - height**2


def apart(a, b, cut):
    # 3 times the least squared distance is
    # (h-k)^2 + R + S - 2 sqrt(R S), with R,S three times radius squared.
    (h, r), (k, s) = a, b
    margin = (h - k) ** 2 + r + s - 3 * cut
    return margin >= 0 and margin**2 >= 4 * r * s


def edges(path):
    return {tuple(sorted(e)) for e in pairwise(path)}


def check(r):
    g = construct(r)
    points = g.points
    adj = g.neighbors()
    frames = g.frames()
    assert len(set(points)) == len(points) == 118 * r + 38
    assert len(set(g.bonds)) == len(g.bonds) == 121 * r + 38
    assert Counter(map(len, adj)) == {2: 114 * r + 38, 3: 2 * r, 4: 2 * r}
    assert Counter(frames.values()) == {-4: 2 * r, -16: 2 * r}
    assert all(d2(points[i], points[j]) == 3 for i, j in g.bonds)
    for ns in adj:
        assert all(d2(points[i], points[j]) == 8 for i, j in combinations(ns, 2))
    all_edges = set(g.bonds)
    assert list(map(len, g.connectors)) == [24] + [18] * (r - 2) + [50 + 24 * r]
    owner = [None] * len(points)
    for i, paths in enumerate(g.routes):
        assert all(len(p) == 22 for p in paths)
        axis = -16 * i - 4 if i else 0
        assert points[paths[0][1]] == (axis,) * 3
        assert points[paths[0][-2]] == (axis - 3,) * 3
        assert g.connectors[i][0] == paths[0][-1]
        assert g.connectors[i][-1] == g.routes[(i + 1) % r][0][0]
        for p in paths:
            assert edges(p) <= all_edges
            hs, rs = zip(*(cylinder(points[j]) for j in p), strict=True)
            assert min(hs) >= 3 * axis - 17 and max(hs) <= 3 * axis + 4
            assert max(rs) < 300
        assert edges(g.connectors[i]) <= all_edges
        action = g.turn_map(i)
        assert sorted(action) == list(range(len(points)))
        assert {tuple(sorted((action[a], action[b]))) for a, b in g.bonds} == all_edges
        for p in paths[:3]:
            for j in p[2:-2]:
                assert owner[j] is None
                owner[j] = i
                assert points[action[j]] == turn(points[j])
                assert action[j] != j and action[action[action[j]]] == j
        assert sum(k != j for k, j in enumerate(action)) == 54
        assert all(action[v] == v for v in frames)
        for v in frames:
            image = [action[j] for j in adj[v]]
            assert sum(a > b for a, b in combinations(image, 2)) % 2 == 0
        for j in range(4):
            word = ["-"] * r
            word[i] = "012-"[j]
            marked = g.perimeter("".join(word))
            assert len(set(marked)) == len(marked) == 62 * r + 38
            chosen = set(marked)
            assert all(len(chosen.intersection(adj[k])) == 2 for k in marked)
            if j < 3:
                word[i] = str((j + 1) % 3)
            assert g.word(action[k] for k in marked) == "".join(word)
    # Check the radial bound of the translated return and the monotone
    # axial leads used to extend the geometry to arbitrary r.
    lane = g.connectors[-1][24:-24]
    assert min(cylinder(points[j])[1] for j in lane) > 3 * 23**2
    assert all(sum(points[j]) > sum(points[i]) for i, j in pairwise(lane))
    for conn in g.connectors[:-1]:
        assert all(sum(points[j]) < sum(points[i]) for i, j in pairwise(conn))
    # Every nonbonded pair starts at squared separation >=8. Pairs moving
    # differently have squared separation >=6 for all relative angles.
    radial = list(map(cylinder, points))
    checked = 0
    for a, b in combinations(range(len(points)), 2):
        if (a, b) in all_edges:
            continue
        assert d2(points[a], points[b]) >= 8
        if owner[a] != owner[b]:
            assert apart(radial[a], radial[b], 6)
            checked += 1
    basis = complete(len(points), g.bonds, [])
    lengths = list(map(len, basis["additions"]))
    assert lengths == [38] * (2 * r) + [42] * r + [62 * r + 38]
    print(
        r,
        "blocks,",
        len(points),
        "carbons, rank",
        len(lengths),
        "perimeter",
        lengths[-1],
        "independent-motion pairs",
        checked,
        "minimum bases",
        36**r,
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run with assertions enabled")
    for r in (3, 4, 5, 8, 9):
        check(r)
