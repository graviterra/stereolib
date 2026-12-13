"""Check small inputs by branching on tree signs and graph-square lengths.
For larger ones check every stratum using separate centred tree sums.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from stereo_all_views import Framework, canonical, cross, dot, regions, sub
from view_centroid_distances import contrasts

ZERO = (0, 0, 0)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def scale(v, k):
    return tuple(a * k for a in v)


def weighted(row, xyz):
    return tuple(
        sum(a * b for a, b in zip(row, coord, strict=True))
        for coord in zip(*xyz, strict=True)
    )


def passes(row, plane):
    """Does the form vanish on the annihilator of these independent rows?"""
    if not plane:
        return row == ZERO
    if len(plane) == 1:
        return cross(row, plane[0]) == ZERO
    return dot(row, cross(*plane)) == 0


def impose(spaces, u, v):
    """Intersect each subspace with either sign choice of the equality."""
    choices = (sub(u, v), add(u, v))
    if ZERO in choices:
        return spaces
    keep = set()
    for space in spaces:
        if any(passes(t, space) for t in choices):
            keep.add(space)
        elif len(space) < 2:
            keep.update(space + (canonical(t),) for t in choices)
    return keep


def distinct(x, y, space):
    # A subspace covered by two subspaces lies in one of them.
    return all(
        any(not passes(sub(v, scale(u, s)), space) for u, v in zip(x, y, strict=True))
        for s in (-1, 1)
    )


def rivals(fw):
    """All compatible tree lift matrices and the spaces they work on."""
    square = set(fw.edges)
    for adj in fw.adj:
        square.update(combinations(sorted(v for v, _ in adj), 2))
    x = [sub(p, fw.xyz[0]) for p in fw.xyz]
    yield x, ()
    for signs in product((1, -1), repeat=len(fw.tree)):
        if signs and signs[0] < 0:
            break
        y = [ZERO] * len(x)
        for (a, b), s in zip(fw.tree, signs, strict=True):
            y[b] = add(y[a], scale(sub(x[b], x[a]), s))
        spaces = {()}
        for a, b in sorted(square):
            spaces = impose(spaces, sub(x[b], x[a]), sub(y[b], y[a]))
            if not spaces:
                break
        for space in spaces:
            if distinct(x, y, space):
                yield y, space


def collision(lifts, rows, only):
    """Check for a tied pair of distinct geometries on any axis."""
    pairs = ((lifts[0], q) for q in lifts[1:]) if only else combinations(lifts, 2)
    for (x, s), (y, t) in pairs:
        spaces = {s}
        for form in t:
            spaces = impose(spaces, form, ZERO)
        for row in rows:
            if spaces:
                spaces = impose(spaces, weighted(row, x), weighted(row, y))
        if any(distinct(x, y, space) for space in spaces):
            return True
    return False


def check_small(fw, *, positive=False):
    lifts = list(rivals(fw))
    for only in [True, False]:
        report = contrasts(fw, input_only=only, positive=positive)
        rows = report["coefficients"]
        assert len(rows) == report["minimum"] <= 2
        assert all(sum(row) == 0 and any(row) for row in rows)
        assert not positive or all(weighted(row, fw.xyz) != ZERO for row in rows)
        assert not collision(lifts, rows, only)
        if rows:
            assert collision(lifts, rows[:-1], only)
    return report


def random_cases():
    rng = Random(158)
    kinds = Counter()
    grid = list(product(range(3), repeat=3))
    for j in range(250):
        n = rng.randrange(2, 8)
        xyz = rng.sample(grid, n)
        edges = [[k, rng.randrange(k)] for k in range(1, n)]
        if j >= 125:
            edges.extend(
                [a, b]
                for a, b in combinations(range(n), 2)
                if [b, a] not in edges and rng.random() < 0.22
            )
        fw = Framework({"xyz": list(map(list, xyz)), "edges": edges})
        report = check_small(fw)
        assert check_small(fw, positive=True)["minimum"] >= report["minimum"]
        kinds[report["reason"]] += 1
    assert len(kinds) == 4
    return kinds


def tree_sums(fw, row):
    sums = list(row)
    for i, j in reversed(fw.tree):
        sums[i] += sums[j]
    assert sums[0] == 0
    return sums


def verify(fw, rows):
    """Compute readouts directly from signed steps and subtree masses."""
    weights = [tree_sums(fw, row) for row in rows]
    steps = [(i, j, sub(fw.xyz[j], fw.xyz[i])) for i, j in fw.tree]
    count = 0
    for reg in regions(fw):
        if len(reg.signs) <= 2:
            continue
        flips = sorted(set(reg.signs))
        whole = flips[-1]
        assert {m ^ whole for m in flips} == set(flips)
        flips = [m for m in flips if m < (m ^ whole)]
        count += len(flips) * (len(flips) - 1) // 2
        u = reg.axis
        if reg.kind == "circle":
            normal = next(d for d in fw.directions if dot(u, d) == 0)
            for a, b in combinations(flips, 2):
                for choices in product((1, -1), repeat=len(rows)):
                    space = {(normal,)}
                    for w, s in zip(weights, choices, strict=True):
                        r = ZERO
                        for i, j, t in steps:
                            r = add(
                                r,
                                scale(
                                    t,
                                    w[j]
                                    * (
                                        (-1 if a >> i & 1 else 1)
                                        - s * (-1 if b >> i & 1 else 1)
                                    ),
                                ),
                            )
                        space = impose(space, r, ZERO)
                    for basis in space:
                        assert len(basis) == 2, "tied throughout a line"
                        h = cross(*basis)
                        x, y = fw.lift(h, a), fw.lift(h, b)
                        assert x == y or x == [-k for k in y]
            continue
        seen = set()
        dz = [(i, j, dot(u, d)) for i, j, d in steps]
        for m in flips:
            key = tuple(
                abs(sum(w[j] * (-z if m >> i & 1 else z) for i, j, z in dz))
                for w in weights
            )
            assert key not in seen
            seen.add(key)
    return count


def bridge_geometry(fw):
    """Independent bridge count and span test for the general-position rule."""
    normals, deep = [], 0
    for j, (a, b) in enumerate(fw.edges):
        queue = [a]
        seen = {a}
        for u in queue:
            for v, k in fw.adj[u]:
                if k != j and v not in seen:
                    seen.add(v)
                    queue.append(v)
        if b in seen:
            continue
        if len(seen) * 2 > len(fw.xyz):
            seen = set(range(len(fw.xyz))) - seen
        if len(seen) > 2:
            deep += 1
        if len(seen) == 2:
            i, k = sorted(seen)
            normals.append(cross(sub(fw.xyz[a], fw.xyz[b]), sub(fw.xyz[i], fw.xyz[k])))
    basis = ()
    for t in normals:
        if len(basis) < 3 and not passes(t, basis):
            basis += (t,)
    return {
        "deep_bridges": deep,
        "two_vertex_arms": len(normals),
        "normal_rank": len(basis),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("structures", type=Path)
    args = parser.parse_args()
    reports = {}
    path = Framework(
        {
            "xyz": [[0, 0, 0], [1, 0, 0], [1, 1, 0], [2, 2, 0], [2, 2, 1]],
            "edges": [[i, i + 1] for i in range(4)],
        }
    )
    reports["path"] = check_small(path)
    assert reports["path"]["reason"] == "incompatible_linear_conditions"
    fixture = {
        "xyz": [
            [1, 2, 1],
            [1, 0, 1],
            [2, 0, 0],
            [0, 0, 2],
            [0, 2, 0],
            [2, 2, 1],
            [1, 1, 1],
        ],
        "edges": [[1, 0], [2, 1], [3, 1], [4, 2], [5, 3], [6, 0]],
    }
    seven = Framework(fixture)
    initial = contrasts(seven, input_only=True)
    pairwise = check_small(seven)
    assert (initial["minimum"], pairwise["minimum"]) == (1, 2)
    assert collision(list(rivals(seven)), initial["coefficients"], False)
    reports["seven"] = {"input": fixture, "reference": initial, "all_pairs": pairwise}
    for f in sorted(args.examples.glob("*.json")):
        reports[f.stem] = check_small(Framework(json.loads(f.read_text())))
    assert all(
        reports[key]["minimum"] == 1 for key in ("chair", "octagon", "four-hands")
    )
    records = sorted(args.structures.glob("*-input.json"))
    assert len(records) == 20
    for f in records:
        case = f.stem.removesuffix("-input")
        fw = Framework(json.loads(f.read_text()))
        report = contrasts(fw)
        n = len(fw.xyz)
        assert (
            verify(fw, report["coefficients"])
            == report["line_pairs"] + report["point_pairs"]
        )
        report["geometry"] = bridge_geometry(fw)
        if n <= 6:
            assert report["minimum"] == 0
        elif case == "cyclodextrin-host":
            assert report["geometry"] == {
                "deep_bridges": 0,
                "two_vertex_arms": 7,
                "normal_rank": 3,
            }
            assert (
                report["minimum"] == 1
                and weighted(report["coefficients"][0], fw.xyz) == ZERO
            )
            pos = contrasts(fw, positive=True)
            assert pos["minimum"] == 2 and all(
                weighted(r, fw.xyz) != ZERO for r in pos["coefficients"]
            )
            assert (
                verify(fw, pos["coefficients"])
                == pos["line_pairs"] + pos["point_pairs"]
            )
            report["positive"] = pos
        else:
            assert report["geometry"]["deep_bridges"] > 0
            assert all(weighted(r, fw.xyz) != ZERO for r in report["coefficients"])
            assert (
                report["minimum"] == 2 and report["reason"] == "two_injective_factors"
            )
            assert report["coefficients"] == [
                [-(n - 1)] + [1] * (n - 1),
                [-n * (n - 1) // 2, *range(1, n)],
            ]
        reports[case] = report
    print(json.dumps({"random": random_cases(), "cases": reports}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    main()
