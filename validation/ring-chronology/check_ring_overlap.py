"""Exact independent challenges for ring witnesses, projections and bad bases."""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, permutations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_overlap import dfs_bags, join, join_tree, solve

PATHS = ((128, 128), (130, 130), (129, 129, 129, 131))
EDGES = ((0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1))


def shifts(weights):
    return {
        abs(sum(x * y for x, y in zip(weights, signs)))
        for signs in product((-1, 1), repeat=len(weights))
    }


def projected(export, report):
    cases = {}
    for name, word in [
        ("unknown", "?" * 8),
        ("last-E", "?" * 7 + "E"),
        ("all-E", "E" * 8),
    ]:
        request = {
            "n": 7,
            "cores": [(*edge, w, s) for edge, w, s in zip(EDGES, sum(PATHS, ()), word)],
        }
        if export:
            (export / f"{name}.json").write_text(json.dumps(request, indent=2) + "\n")
        cases[name] = solve(**request)
    assert cases["last-E"]["lifts"] == cases["all-E"]["lifts"] == 0
    assert cases["unknown"]["possible"] == ["EZ"] * 7 + ["Z"]
    actual, local = {}, []
    for letters in product("ZE", repeat=8):
        word = "".join(letters)
        cores = [(*edge, w, s) for edge, w, s in zip(EDGES, sum(PATHS, ()), letters)]
        ans = solve(7, cores)
        active = [w if s == "E" else 0 for u, v, w, s in cores]
        a, b, c = map(shifts, (active[:2], active[2:4], active[4:]))
        if a & b and b & c and a & c:
            local.append(word)
        assert bool(a & b & c) == bool(ans["lifts"])
        if ans["lifts"]:
            actual[word] = ans["lifts"]
    assert set(local) - set(actual) == {"E" * 8}
    assert set(actual) == {
        a + b + c + "Z"
        for a, b, c in product(("ZZ", "EE"), ("ZZ", "EE"), ("ZZZ", "ZEE", "EZE", "EEZ"))
    }
    assert sum(actual.values()) == cases["unknown"]["lifts"] == 1440
    if report:
        assert actual == json.loads(report.read_text())["words"]
    # Minimax tolerance over all assignments with last E. A path with m
    # active cores and nominal signed sum d gives [d-m*r,d+m*r].
    paths = []
    for i, weights in enumerate(PATHS):
        states = set()
        for signs in product((-1, 0, 1), repeat=len(weights)):
            if i < 2 or signs[-1]:
                states.add(
                    (sum(w * s for w, s in zip(weights, signs)), sum(map(abs, signs)))
                )
        paths.append(sorted(states))

    def radius(rows):
        return max(
            Fraction(abs(u - v), a + b) if a + b else Fraction(0)
            for (u, a), (v, b) in combinations(rows, 2)
        )

    minimum = min(map(radius, product(*paths)))
    assert minimum == Fraction(1, 3)
    return {
        "cases": cases,
        "words": actual,
        "false_positives": sorted(set(local) - set(actual)),
        "min_error_in_jump_units": str(minimum),
        "error_profiles": len(list(product(*paths))),
    }


def graph_checks():
    """Test path and vertex scopes, including higher-arity constraints."""
    rng = Random(7132)
    counts = Counter()
    for n in range(7):
        pairs = list(combinations(range(n), 2))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
            bags = dfs_bags(n, edges)
            scopes = [b.vertices for b in bags]
            join_tree(scopes)
            join_tree([b.edges for b in bags])
            assert set().union(*map(set, scopes)) == set(range(n))
            assert set().union(*(set(b.edges) for b in bags)) == set(range(len(edges)))
            for bag in bags:
                route = bag.vertices + bag.vertices[: int(bag.closed)]
                assert len(set(bag.vertices)) == len(bag.vertices)
                assert [edges[e][::s] for e, s in bag.walk] == list(pairwise(route))
            counts["graphs"] += 1
            if n > 5 and mask % 53:
                continue
            cliques = [
                c
                for k in range(1, n + 1)
                for c in combinations(range(n), k)
                if all(p in edges for p in combinations(c, 2))
            ]
            assert all(any(set(c) <= set(scope) for scope in scopes) for c in cliques)
            counts["cliques"] += len(cliques)
            # Arbitrary, potentially inconsistent binary-valued rows per bag.
            tables = [
                [r for r in product((0, 1), repeat=len(s)) if rng.randrange(3)]
                for s in scopes
            ]
            result = join(scopes, tables)
            feasible = [
                x
                for x in product((0, 1), repeat=n)
                if all(tuple(x[i] for i in s) in t for s, t in zip(scopes, tables))
            ]
            assert result.count == len(feasible)
            assert result.supported == [
                {tuple(x[i] for i in s) for x in feasible} for s in scopes
            ]
            if feasible:
                assert tuple(result.witness[i] for i in range(n)) in feasible
            else:
                assert result.witness is None
            counts["finite_relations"] += 1
    return dict(counts)


def direct(n, cores):
    """Independent shoulder-by-shoulder enumeration. No tree basis."""
    result = Counter()
    for signs in product((-1, 1), repeat=2 * len(cores)):
        left, right = signs[::2], signs[1::2]
        word = "".join("E" if l != r else "Z" for l, r in zip(left, right))
        if any(t not in (s, "?") for s, (_, _, _, t) in zip(word, cores)):
            continue
        links = [[] for _ in range(n)]
        for l, r, (u, v, w, _) in zip(left, right, cores):
            links[u].append((v, w * (r - l)))
            links[v].append((u, w * (l - r)))
        pos = {}
        ok = True
        for root in range(n):
            if root in pos:
                continue
            pos[root] = 0
            todo = [root]
            while todo:
                u = todo.pop()
                for v, delta in links[u]:
                    if v not in pos:
                        todo.append(v)
                    ok &= pos.setdefault(v, pos[u] + delta) == pos[u] + delta
        if ok:
            result[word] += 1
    return result


def challenge(n, cores):
    actual = solve(n, cores)
    reference = direct(n, cores)
    assert actual["lifts"] == sum(reference.values())
    assert actual["possible"] == [
        "".join(sorted({word[i] for word in reference})) for i in range(len(cores))
    ]
    witness = actual["witness"]
    if not reference:
        assert witness is None
        return
    assert witness["word"] in reference
    for (u, v, w, _), s, h in zip(
        cores, witness["word"], witness["twice_alkene_heights"]
    ):
        a, b = (2 * witness["junctions"][x] - h for x in (u, v))
        assert abs(a) == abs(b) == w and (a * b < 0) == (s == "E")


def random_queries():
    rng = Random(293802)
    for _ in range(512):
        n = rng.randrange(1, 8)
        challenge(
            n,
            [
                (
                    rng.randrange(n),
                    rng.randrange(n),
                    rng.randrange(1, 5),
                    rng.choice("EZ?"),
                )
                for _ in range(rng.randrange(7))
            ],
        )
    for word in product("EZ?", repeat=3):
        challenge(3, [(i, (i + 1) % 3, 1, s) for i, s in enumerate(word)])
    assert solve(3, [(i, (i + 1) % 3, 1, "?") for i in range(3)])["lifts"] == 20
    for bad in (
        {},
        "",
        [None],
        [[0, 0, 1]],
        [{"x": 0}],
        [[0, 1, 1, "E"]],
        [[0, 0, True, "E"]],
    ):
        try:
            solve(1, bad)
        except (TypeError, ValueError):
            continue
        raise AssertionError("accepted malformed cores")
    assert solve(0, [])["lifts"] == 1
    return 512 + 27 + 1


def tree_paths(n, tree):
    adj = [[] for _ in range(n)]
    for i, (x, y) in enumerate(tree):
        adj[x].append((y, i))
        adj[y].append((x, i))
    paths = {}
    for root in range(n):
        stack = [(root, ())]
        while stack:
            x, p = stack.pop()
            if root < x:
                paths[root, x] = p
            for y, i in adj[x]:
                if i not in p:
                    stack.append((y, (*p, i)))
    return paths


def alternating(paths, size):
    # Chosen columns cut out a polygon in the restricted path family.
    for k in range(3, size + 1):
        for cols in combinations(range(size), k):
            pairs = {frozenset(cols).intersection(p) for p in paths}
            for tail in permutations(cols[1:]):
                cycle = cols[:1] + tail
                if all(
                    frozenset((x, y)) in pairs
                    for x, y in zip(cycle, cycle[1:] + cycle[:1])
                ):
                    return cycle
    return None


def bad_trees():
    counts = Counter()
    for n in range(2, 6):
        pairs = list(combinations(range(n), 2))
        for tree in combinations(pairs, n - 1):
            # Connected with n-1 edges implies a tree.
            reached = {0}
            for _ in range(n):
                for x, y in tree:
                    if x in reached or y in reached:
                        reached.update((x, y))
            if len(reached) < n:
                continue
            paths = tree_paths(n, tree)
            extra = [p for p in pairs if p not in tree]
            for mask in range(1 << len(extra)):
                chords = [e for i, e in enumerate(extra) if mask >> i & 1]
                scopes = [paths[e] for e in chords]
                cycle = alternating(scopes, n - 1)
                try:
                    join_tree(scopes)
                except ValueError:
                    assert cycle
                else:
                    assert not cycle
                    counts["safe"] += 1
                    continue
                counts["unsafe"] += 1
                chosen = set(cycle)
                opposite = set(cycle[:2])
                # Work with outward signs on the star after contraction.
                tables = []
                weights = []
                for p in scopes:
                    cut = chosen.intersection(p)
                    assert len(cut) <= 2
                    w = 2 if cut == opposite else int(len(cut) == 1)
                    weights.append(w)
                    rows = [
                        row
                        for row in product(
                            *[(-1, 1) if i in chosen else (0,) for i in p]
                        )
                        if len(cut) != 2 or (sum(row) == 0) == (w == 2)
                    ]
                    assert rows
                    tables.append(rows)
                for i, j in combinations(range(len(scopes)), 2):
                    shared = sorted(set(scopes[i]) & set(scopes[j]))

                    def view(t, common=shared, scopes=scopes, tables=tables):
                        return {
                            tuple(r[scopes[t].index(x)] for x in common)
                            for r in tables[t]
                        }

                    assert view(i) == view(j)
                jumps = [int(i in chosen) for i in range(n - 1)] + weights
                cores = [
                    (u, v, w or 1, "E" if w else "Z")
                    for (u, v), w in zip([*tree, *chords], jumps)
                ]
                # Z choices can be factored out. Test the metric directly.
                assert not any(
                    all(abs(h[u] - h[v]) == w for (u, v, _, _), w in zip(cores, jumps))
                    for h in product((-1, 0, 1), repeat=n)
                )
    return dict(counts)


def k4():
    data = []
    for last in (3, 5):
        paths = list(combinations(range(4), 2))
        weights = [(1, last if e == (0, 3) else 3) for e in paths]

        def table(verts, ws=weights, paths=paths):
            pairs = list(zip(verts, verts[1:] + verts[:1]))
            ids = [paths.index(tuple(sorted(p))) for p in pairs]
            choices = [
                tuple(x + y for x in (-1, 1) for y in (-ws[i][1], ws[i][1]))
                for i in ids
            ]
            return ids, [
                r
                for r in product(*choices)
                if sum(s if u < v else -s for (u, v), s in zip(pairs, r)) == 0
            ]

        faces = [table(c) for c in combinations(range(4), 3)]
        assert all(len(t) == 6 for _, t in faces)
        for (a, t), (b, r) in combinations(faces, 2):
            (e,) = set(a) & set(b)
            assert {x[a.index(e)] for x in t} == {y[b.index(e)] for y in r}
            assert sum(x[a.index(e)] == y[b.index(e)] for x in t for y in r) == 10
        assert all(table((0, *p))[1] for p in permutations((1, 2, 3)))
        rings = [table(c) for c in ((0, 1, 2), (0, 1, 2, 3), (1, 2, 3))]
        result = join([tuple(s) for s, t in rings], [t for s, t in rings])
        cores = [
            core
            for i, ((u, v), (_, w)) in enumerate(zip(paths, weights))
            for core in [(u, i + 4, 1, "E"), (i + 4, v, w, "E")]
        ]
        assert solve(10, cores)["lifts"] == result.count == (0 if last == 3 else 4)
        data.append(
            {
                "jump": last,
                "before": [len(t) for s, t in rings],
                "after": list(map(len, result.supported)),
                "global": result.count,
            }
        )
    return data


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--molecule-report", type=Path)
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    print(
        json.dumps(
            {
                "theta": projected(args.export, args.molecule_report),
                "K4": k4(),
                "graphs": graph_checks(),
                "queries": random_queries(),
                "bases": bad_trees(),
            },
            indent=2,
            sort_keys=True,
        )
    )
