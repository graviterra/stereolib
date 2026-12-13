"""Test small graphs against vertex deletions, and exact minima against
all tree lift signs and linear subspace intersections.
"""

import argparse
import json
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from atom_distance_panels import (
    adjacency,
    candidate_pairs,
    demands,
    geometric,
    graph,
    satisfies,
)
from check_view_centroid_distances import ZERO, add, distinct, impose, passes, rivals
from hand_distance_panels import design, relative_demands
from stereo_all_views import Framework, bits, sub


def components(n, edges, omit=()):
    ids = {i: i for i in range(n) if i not in omit}
    for a, b in edges:
        if a in ids and b in ids and ids[a] != ids[b]:
            x, y = ids[a], ids[b]
            ids = {i: x if k == y else k for i, k in ids.items()}
    return [{i for i in ids if ids[i] == k} for k in set(ids.values())]


def direct(n, edges, extra):
    stars = [{i} for i in range(n)]
    for a, b in edges:
        stars[a].add(b)
        stars[b].add(a)
    square = set(extra)
    for star in stars:
        square.update(combinations(sorted(star), 2))
    movements = set()
    separated = False
    for k in range(1, 4):
        for deleted in combinations(range(n), k):
            pieces = components(n, square, deleted)
            if len(pieces) > 1:
                separated = True
                for vertices in pieces:
                    movements.add(
                        sum(
                            1 << i
                            for i, s in enumerate(stars)
                            if len(s) >= 4 and vertices & s
                        )
                    )
    return separated, movements


def span(moves, marked):
    masks = {0, marked}
    for m in moves:
        masks |= {x ^ m for x in masks}
    return masks


def subset(seq):
    for k in range(len(seq) + 1):
        yield from combinations(seq, k)


def check_graph(n, edges, rng, exhaust):
    adj = adjacency(n, list(edges))
    reqs = demands(adj)
    candidates = candidate_pairs(adj)
    marked = sum(1 << i for i, a in enumerate(adj) if a.bit_count() >= 3)
    choices = (
        list(subset(candidates))
        if exhaust
        else [(), tuple(rng.sample(candidates, rng.randint(0, len(candidates))))]
    )
    best = bestlocal = None
    for extra in choices:
        separated, moves = direct(n, edges, extra)
        assert satisfies(adj, reqs, list(extra)) == (not separated)
        req, blocks = relative_demands(adj, marked, list(extra), None)
        complete = not (moves - {0, marked})
        assert (not req) == complete
        assert span(moves, marked) == span(
            {sum(1 << i for i in b) for b in blocks}, marked
        )
        if not separated and best is None:
            best = len(extra)
        if complete and bestlocal is None:
            bestlocal = len(extra)
        for tests in subset(list(bits(marked))):
            if len(tests) % 2 == 1:
                continue
            mask = sum(1 << i for i in tests)
            assert bool(relative_demands(adj, marked, list(extra), mask)[0]) == any(
                (m & mask).bit_count() % 2 for m in moves
            )
    if exhaust:
        data = {"vertices": n, "edges": list(edges)}
        assert graph(data)["minimum"] == best and design(data)["minimum"] == bestlocal
    return len(choices)


def check_graphs():
    rng = Random(6712)
    count = total = 0
    for n in range(2, 6):
        for edges in subset(list(combinations(range(n), 2))):
            if len(components(n, edges)) == 1:
                total += check_graph(n, edges, rng, True)
                count += 1
    for j in range(130):
        n = rng.randrange(6, 11)
        edges = [(rng.randrange(i), i) for i in range(1, n)]
        edges.extend(
            e
            for e in combinations(range(n), 2)
            if e not in edges and rng.random() < 0.09
        )
        total += check_graph(n, edges, rng, False)
    return {"all_through_five": count, "larger_random": 130, "augmentations": total}


def ambiguous(fw, lifts, observed, marked=None, parity=None):
    for (x, s), (y, t) in combinations(lifts, 2):
        spaces = {s}
        for form in t:
            spaces = impose(spaces, form, ZERO)
        for a, b in observed:
            spaces = impose(spaces, sub(x[a], x[b]), sub(y[a], y[b]))
        for space in spaces:
            if marked is None:
                if distinct(x, y, space):
                    return True
                continue
            flipped = set()
            for i in marked:
                inc = [(sub(x[j], x[i]), sub(y[j], y[i])) for j, _ in fw.adj[i]]
                same = all(passes(sub(a, b), space) for a, b in inc)
                opposite = all(passes(add(a, b), space) for a, b in inc)
                assert same != opposite
                if opposite:
                    flipped.add(i)
            if parity is not None:
                if len(flipped & parity) % 2:
                    return True
            elif 0 < len(flipped) < len(marked):
                return True
    return False


def check_optimum(data, rng):
    fw = Framework(data)
    lifts = list(rivals(fw))
    missing = candidate_pairs(adjacency(len(fw.xyz), fw.edges))
    known = rng.sample(missing, min(len(missing), rng.randrange(3)))
    marked = set(fw.sites)
    target = set(rng.sample(fw.sites, 2 * (len(marked) // 2)))
    for local, p in [(None, None), (marked, None), (marked, target)]:
        given = [] if local is None else known
        result = (
            geometric(data)
            if local is None
            else design(
                {**data, "known": given}, product=None if p is None else sorted(p)
            )
        )
        assert not ambiguous(fw, lifts, given + result["pairs"], local, p)
        k = len(result["pairs"])
        if k:
            # Every smaller panel is contained in one of size k-1.
            for opt in combinations([e for e in missing if e not in given], k - 1):
                assert ambiguous(fw, lifts, given + list(opt), local, p)
    return 3


def geometry(examples):
    rng = Random(24089)
    grid = list(product(range(3), repeat=3))
    count = 0
    for j in range(120):
        n = rng.randrange(2, 8)
        edges = [(rng.randrange(i), i) for i in range(1, n)]
        edges.extend(
            e
            for e in combinations(range(n), 2)
            if e not in edges and rng.random() < 0.15
        )
        xyz = [list(p) for p in rng.sample(grid, n)]
        count += check_optimum({"xyz": xyz, "edges": list(map(list, edges))}, rng)
    cases = {}
    for name in ("chair", "octagon", "four-hands"):
        data = json.loads((examples / (name + ".json")).read_text())
        answer = geometric(data)
        cases[name] = {"geometry": answer, "hands": design(data)}
        if name == "chair":
            assert answer["pairs"] == [(0, 3), (1, 4), (2, 5)]
            count += check_optimum(data, rng)
        if name == "octagon":
            assert answer["minimum"] == 1
    return {"small_minima": count, "examples": cases}


def invalid():
    for fn, data in [
        (graph, {"vertices": 10**30, "edges": []}),
        (graph, {"vertices": 3, "edges": [[0, 1], [1, 0]]}),
        (design, {"vertices": 4, "edges": [[0, 1], [2, 3], [1, 2]], "sites": [1]}),
        (design, {"vertices": 3, "edges": [[0, 1], [1, 2]], "known": [[0, 2]]}),
        (geometric, {"xyz": [[0, 0, 0], [0, 1, 1]], "edges": []}),
    ]:
        try:
            fn(data)
        except ValueError:
            continue
        raise AssertionError("rejected input expected")
    try:
        design({"vertices": 4, "edges": [[0, 1], [0, 2], [0, 3]]}, product=[0])
    except ValueError:
        return
    raise AssertionError("odd product cannot distinguish global mirrors")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    args = parser.parse_args()
    invalid()
    print(
        json.dumps(
            {"graphs": check_graphs(), "geometry": geometry(args.examples)}, indent=2
        )
    )
