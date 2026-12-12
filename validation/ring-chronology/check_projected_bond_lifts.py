#!/usr/bin/env python3
"""Replay exact bond-height reconstruction, graph block counts and sharp ring counts."""

import json
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path

from check_projected_volume_constraints import check_array_fields, sign, volume

TOOLS = Path(__file__).resolve().parents[2] / "tools"
sys.path.insert(0, str(TOOLS))
from projected_bond_lifts import RadicalHeight, lifts


def edges_for(points, pairs, residuals):
    edges = []
    for (u, v), r in zip(pairs, residuals, strict=True):
        dx, dy = (a - b for a, b in zip(points[u], points[v]))
        edges.append((u, v, r + dx * dx + dy * dy))
    return edges


def component_count(vertices, pairs):
    remaining = set(vertices)
    count = 0
    while remaining:
        found = [remaining.pop()]
        for u in found:
            for i, j in pairs:
                if i == u and j in remaining:
                    remaining.remove(j)
                    found.append(j)
                elif j == u and i in remaining:
                    remaining.remove(i)
                    found.append(i)
        count += 1
    return count


def generic_graphs():
    # From the block-cut tree, b = 1 + sum_v(cc(G-v) - 1), including bridges.
    # This deletion oracle does not reuse the solver's spanning tree.
    tested = Counter()
    for n in range(1, 6):
        vertices = set(range(n))
        pairs = list(combinations(range(n), 2))
        points = [(v, v*v) for v in range(n)]
        original = [4**v - 1 for v in range(n)]
        for mask in range(1 << len(pairs)):
            chosen = [edge for i, edge in enumerate(pairs) if mask >> i & 1]
            if component_count(vertices, chosen) != 1:
                continue
            blocks = 1 + sum(component_count(vertices - {v}, chosen) - 1 for v in vertices)
            residuals = [(original[i] - original[j])**2 for i, j in chosen]
            answers = list(lifts(points, edges_for(points, chosen, residuals)))
            assert tuple(original) in answers
            assert len(answers) == len(set(answers)) == 2**blocks
            for z in answers:
                assert z[0] == 0
                assert [(z[u] - z[v])**2 for u, v in chosen] == residuals
            tested[n] += 1
    assert list(tested.values()) == [1, 1, 4, 38, 728]
    return sum(tested.values())


HEXAGON = [(2, 0), (1, 2), (-1, 2), (-2, 0), (-1, -2), (1, -2)]


def ring_edges(points, residuals):
    n = len(points)
    return edges_for(points, [(v, (v+1) % n) for v in range(n)], residuals)


def sharp_ring_counts():
    # A sign word closes precisely when its positive subset sums to half the
    # perimeter of the one-dimensional height walk. Check the even/odd sharp
    # bound and its attaining examples against the actual lifted coordinates.
    for n in range(3, 13):
        k = n // 2
        points = [(i, i*i) for i in range(n)]
        bound = 2 * comb(2*k, k-1) if n % 2 else comb(n, k)
        magnitudes = [1] * n
        if n % 2:
            assert not list(lifts(points, ring_edges(points, magnitudes)))
            magnitudes[-1] = 2
        edges = ring_edges(points, [m*m for m in magnitudes])
        answers = set(lifts(points, edges))
        assert len(answers) == bound
        for z in answers:
            assert [abs(z[(i+1) % n] - z[i]) for i in range(n)] == magnitudes

        if n <= 8:
            # Independent subset-sum enumeration includes nonextremal weights.
            for weights in combinations_with_replacement(range(1, 5), n):
                ways = Counter([0])
                for w in weights:
                    ways += Counter({s + w: count for s, count in ways.items()})
                assert (0 if sum(weights) % 2 else ways[sum(weights)//2]) <= bound


def six_site_orientations():
    edges = ring_edges(HEXAGON, [1] * 6)
    assert [length for _, _, length in edges] == [6, 5, 6, 6, 5, 6]
    actual = set(lifts(HEXAGON, edges))
    assert len(actual) == 20 and len(list(lifts(HEXAGON, edges[:-1]))) == 32
    generic = ring_edges(HEXAGON, [(4**i - 4**((i+1) % 6))**2 for i in range(6)])
    assert len(list(lifts(HEXAGON, generic))) == 2
    assert len(list(lifts(HEXAGON, generic[:-1]))) == 32

    # Independent walk enumeration and direct 3-D determinants for all words.
    expected = set()
    for pos in combinations(range(6), 3):
        z = [0]
        for i in range(5):
            z.append(z[-1] + (1 if i in pos else -1))
        expected.add(tuple(z))
    assert actual == expected
    rows = [(0, 1, 2, 3), (1, 2, 3, 4), (0, 2, 4, 5)]
    for word in product((-1, 0, 1), repeat=3):
        locks = [dict(sites=r, sign=s) for r, s in zip(rows, word)]
        answers = set(lifts(HEXAGON, edges, locks))
        assert answers == {z for z in expected if tuple(sign(volume(HEXAGON, z, r))
                                                         for r in rows) == word}
    positive = [dict(sites=r, sign="+") for r in rows]
    assert [len(list(lifts(HEXAGON, edges, positive[:i]))) for i in range(4)] == [20, 10, 2, 1]
    assert list(lifts(HEXAGON, edges, positive)) == [(0, 1, 0, -1, 0, 1)]
    assert set(lifts(HEXAGON, edges[::-1], anchor=4)) == {
        tuple(h - z[4] for h in z) for z in actual
    }


def radicals_and_degeneracies():
    tri = [(0, 0)] * 3
    closed = list(lifts(tri, ring_edges(tri, [2, 8, 18])))
    assert len(closed) == 2
    assert (0, RadicalHeight(((2, 1),)), RadicalHeight(((2, 3),))) in closed
    assert not list(lifts(tri, ring_edges(tri, [2, 3, 5])))
    # Square roots 1/sqrt(2), 2sqrt(2)/3 and 7sqrt(2)/6 close exactly.
    assert len(list(lifts(tri, ring_edges(tri, [Fraction(1, 2), Fraction(8, 9),
                                                 Fraction(49, 18)])))) == 2

    points = [(0, 0), (1, 0), (0, 1), (0, 0)]
    # Both square classes must cancel independently around the cycle.
    closed = list(lifts(points, ring_edges(points, [2, 3, 2, 3])))
    assert len(closed) == 4
    assert all(len(z[2].terms) == 2 for z in closed)
    path = [(0, 1), (1, 2), (2, 3)]
    row = (0, 1, 2, 3)

    def counts(projected, edges):
        return [len(list(lifts(projected, edges, [dict(sites=row, sign=s)]))) for s in (-1, 0, 1)]

    # Determinant equals the last height on this projection.
    assert counts(points, edges_for(points, path, [2, 8, 18])) == [3, 2, 3]
    mixed = list(lifts(points, edges_for(points, path, [2, 3, 0])))
    assert len(mixed) == 4 and all(len(z[-1].terms) == 2 for z in mixed)
    assert counts(points, edges_for(points, path, [2, 3, 0])) == [2, 0, 2]
    flat = [(i, 2*i) for i in range(4)]
    assert counts(flat, edges_for(flat, path, [2, 3, 0])) == [0, 4, 0]

    # Pell neighbours force cancellation far below ordinary floating precision.
    # The row is z3 - q*z1 and p^2 - 2q^2 = 1, so its sign equals sign(z3).
    p, q = 3, 2
    for _ in range(7):
        p, q = p*p + 2*q*q, 2*p*q
    assert p*p - 2*q*q == 1
    points[-1] = (q, 0)
    star = edges_for(points, [(0, 1), (0, 2), (0, 3)], [2, 0, p*p])
    for s in (-1, 1):
        selected = list(lifts(points, star, [dict(sites=row, sign=s)]))
        assert len(selected) == 2 and all(z[3] == s*p for z in selected)
    assert not list(lifts(points, star, [dict(sites=row, sign=0)]))

    assert list(lifts([(0, 0)], [])) == [(0,)]
    assert list(lifts(tri[:1], [(0, 0, 0)])) == [(0,)]
    assert not list(lifts(tri[:1], [(0, 0, 1)]))
    assert len(list(lifts(tri[:2], [(0, 1, 2), (1, 0, 2)]))) == 2
    assert not list(lifts(tri[:2], [(0, 1, 2), (1, 0, 3)]))
    assert not list(lifts([(0, 0), (1, 0)], [(1, 0, Fraction(1, 2))]))
    tiny = Fraction(1, 2**100)
    assert set(lifts(tri[:2], [(1, 0, tiny*tiny)])) == {(0, tiny), (0, -tiny)}
    try:
        list(lifts(tri, [(1, 2, 0)]))
    except ValueError as error:
        assert "connected" in str(error)
    else:
        raise AssertionError("disconnected graph requires an additive gauge per component")
    # Zero bonds yield one lift even beyond the Python recursion limit.
    n = 1200
    assert list(lifts([(0, 0)] * n, [(i-1, i, 0) for i in range(1, n)])) == [(0,) * n]


def command_line():
    script = "projected_bond_lifts.py"
    check_array_fields(script, {"points": [[0, 0]], "edges": [], "constraints": []})
    # Compact scientific notation exercises conversion of a 4501-digit output.
    request = {"points": [[0, 0], [0, 0]], "edges": [[0, 1, "1e9000"]]}
    result = subprocess.run([sys.executable, TOOLS / script], input=json.dumps(request),
                            check=True, text=True, capture_output=True)
    height = "1" + "0" * 4500
    answer = json.loads(result.stdout)
    assert answer == {"count": 2, "lifts": [["0", height], ["0", "-" + height]]}
    for options in ([], ["--count-only"]):
        result = subprocess.run([sys.executable, TOOLS / "projected_bond_lifts.py", *options],
                                input='{"points":[[0,0],[0.5,0]],"edges":[[0,1,2.25]]}',
                                check=True, text=True, capture_output=True)
        answer = json.loads(result.stdout)
        assert answer["count"] == 2
        if not options:
            assert answer["lifts"] == [
                ["0", {"terms": [[2, "1"]]}], ["0", {"terms": [[2, "-1"]]}]
            ]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    graph_count = generic_graphs()
    sharp_ring_counts()
    six_site_orientations()
    radicals_and_degeneracies()
    command_line()
    print(f"Verified {graph_count} connected labelled graphs through five sites, sharp ring counts "
          "for n=3..12, the 20/10/2/1 hexagon, exact radical signs and degenerate bonds.")
