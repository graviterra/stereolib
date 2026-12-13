"""Check minimum ring completions against exhaustive simple-cycle spans.

The oracle enumerates vertex orderings, then stores every attainable
symmetric difference as a set of edges. It uses neither shortest paths
nor binary elimination. Equality at every length cutoff checks the
whole sorted length profile of the added rings.
"""

import sys
from itertools import combinations, permutations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_span import complete, paired_paths


def vector(ring):
    return frozenset(tuple(sorted((ring[i - 1], v))) for i, v in enumerate(ring))


def all_cycles(n):
    for length in range(3, n + 1):
        for vertices in combinations(range(n), length):
            for tail in permutations(vertices[1:]):
                if tail[0] < tail[-1]:
                    ring = (vertices[0], *tail)
                    yield ring, vector(ring)


def subsets(values):
    for k in range(len(values) + 1):
        yield from combinations(values, k)


def extend(space, edges):
    if edges not in space:
        space.update({x ^ edges for x in space})


def check(n, edges, cycles, supplied):
    answer = complete(n, iter(edges), map(iter, supplied))
    reversed_edges = [(v, u) for u, v in reversed(edges)]
    assert answer == complete(n, reversed_edges, [c[::-1] for c in reversed(supplied)])
    expected = {frozenset()}
    for ring in supplied:
        extend(expected, vector(ring))
    assert len(expected) == 1 << answer["input_rank"]
    observed = expected.copy()
    additions = answer["additions"]
    assert list(map(len, additions)) == sorted(map(len, additions))
    for ring in additions:
        assert 3 <= len(ring) <= n and len(set(ring)) == len(ring)
        assert ring[0] == min(ring) and ring[1] < ring[-1]
        assert vector(ring) <= set(edges)
    for length in range(3, n + 1):
        for ring, mask in cycles.items():
            if len(ring) == length:
                extend(expected, mask)
        for ring in additions:
            if len(ring) == length:
                assert vector(ring) not in observed
                extend(observed, vector(ring))
        assert observed == expected
    assert len(observed) == 1 << answer["cycle_rank"]
    assert len(additions) == answer["cycle_rank"] - answer["input_rank"]


def exhaustive():
    graphs = cases = 0
    for n in range(6):
        possible = dict(all_cycles(n))
        for edges in subsets(list(combinations(range(n), 2))):
            graphs += 1
            graph = set(edges)
            cycles = {c: v for c, v in possible.items() if v <= graph}
            profile = paired_paths(n, edges)
            assert profile["cactus"] == all(
                a.isdisjoint(b) for a, b in combinations(cycles.values(), 2)
            )
            assert profile["coherent_bits"] == len(set().union(*cycles.values()))
            if n <= 4:
                check_lifts(n, edges, profile)
            rings = tuple(cycles)
            if n <= 4:
                families = list(subsets(rings))
            else:
                families = [(), *((c,) for c in rings)]
                if len(rings) >= 2:
                    families.extend((rings[-2:], rings))
            if rings:
                # One dependent input repeated in all three presentations.
                c = rings[-1]
                families.append((c, c[::-1], c[1:] + c[:1]))
            for supplied in families:
                check(n, edges, cycles, supplied)
                cases += 1
    assert graphs == 1100
    print(graphs, "simple graphs through five vertices,", cases, "input families")


def check_lifts(n, edges, profile):
    # Replace each base edge by two paths through fresh vertices. Check
    # the minimum weight independently on the expanded graph. Then count
    # common choices directly, without using the number of nonbridges.
    paths = {e: (n + 2 * i, n + 2 * i + 1) for i, e in enumerate(edges)}
    expanded = [(v, w) for e, pair in paths.items() for w in pair for v in e]
    rings = complete(n + 2 * len(edges), expanded, [])["additions"]
    basis = profile["base_basis"]
    assert len(rings) == len(edges) + len(basis)
    assert sum(map(len, rings)) == 4 * len(edges) + 2 * profile["lift_bits"]
    edges_in_order = [e for ring in basis for e in vector(ring)]
    assert len(edges_in_order) == profile["lift_bits"]
    coherent = 0
    for selection in range(1 << len(edges_in_order)):
        choices = {}
        for i, e in enumerate(edges_in_order):
            mid = paths[e][selection >> i & 1]
            if choices.setdefault(e, mid) != mid:
                break
        else:
            coherent += 1
    assert coherent == 1 << profile["coherent_bits"]


def disconnected():
    # Two cyclic components, a bridge, a tree component and an isolated vertex.
    rings = [(0, 1, 2), (3, 4, 5), (3, 5, 6), (3, 4, 5, 6)]
    cycles = {c: vector(c) for c in rings}
    edges = set.union({(6, 7), (8, 9)}, *cycles.values())
    for supplied in subsets(rings):
        check(11, sorted(edges), cycles, supplied)


def large():
    # Sixty disjoint shortcuts on a perimeter. A cycle outside the span
    # of the local octagons must traverse all sixty seven-edge gaps.
    n = 840
    edges = [(i, (i + 1) % n) for i in range(n)]
    edges.extend((i, i + 7) for i in range(0, n, 14))
    assert len(edges) == 900
    answer = complete(n, edges, [])
    assert answer["cycle_rank"] == 61 and answer["input_rank"] == 0
    assert list(map(len, answer["additions"])) == [8] * 60 + [480]
    supplied = [range(n), range(8), range(14, 22), range(28, 36)]
    answer = complete(n, edges, supplied)
    assert answer["input_rank"] == 4
    assert list(map(len, answer["additions"])) == [8] * 57
    assert complete(n, edges, supplied + answer["additions"])["input_rank"] == 61
    print("840 vertices, 900 edges, 61 independent cycles, 57 additions to four rings")


def invalid():
    path = [(0, 1), (1, 2)]
    triangle = [*path, (2, 0)]
    for args in [
        (-1, [], []),
        (True, [], []),
        (3, None, []),
        (3, [(1, 1)], []),
        (3, [*path, (1, 0)], []),
        (3, [(0, 3)], []),
        (3, [(-1, 0)], []),
        (3, [(0, True)], []),
        (3, [(0, 1, 2)], []),
        (3, path, [[0, 1, 2]]),
        (3, triangle, None),
        (3, triangle, [[1, 2]]),
        (3, triangle, [[0, 1, 2, 0]]),
        (3, triangle, [[0, 1, 1, 2]]),
        (3, triangle, [[0, 1, 3]]),
        (3, triangle, [[0, 1.0, 2]]),
    ]:
        try:
            complete(*args)
        except ValueError:
            continue
        raise AssertionError(args)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    invalid()
    exhaustive()
    disconnected()
    large()
