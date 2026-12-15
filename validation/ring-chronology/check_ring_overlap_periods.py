"""Independent finite replay of the additive cycle-period criterion for ring jumps.

Input graphs here are simple, with integer absolute jumps. Zero jumps have
no sign. The comparison is of entire sets of attainable period maps, not
just existence. No API from the ring table solver is used.
"""

from __future__ import annotations

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

Edge = tuple[int, int]
Vector = tuple[int, ...]
Periods = tuple[Vector, ...]


@lru_cache(maxsize=128)
def topology(n: int, edges: tuple[Edge, ...]):
    """Enumerate simple cycles up to reversal, and identify a forest basis."""
    adj = [[] for _ in range(n)]
    assert len({tuple(sorted(e)) for e in edges}) == len(edges)
    parts = list(range(n))
    chords = []
    for i, (u, v) in enumerate(edges):
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u].append((v, i, 1))
        adj[v].append((u, i, -1))
        if parts[u] == parts[v]:
            chords.append(i)
        else:
            parts = [parts[u] if p == parts[v] else p for p in parts]

    cycles = []
    row = [0] * len(edges)

    def visit(path):
        for v, i, sign in adj[path[-1]]:
            if v == path[0] and len(path) >= 3 and path[1] < path[-1]:
                row[i] = sign
                cycles.append(tuple(row))
                row[i] = 0
            elif v > path[0] and v not in path:
                row[i] = sign
                visit((*path, v))
                row[i] = 0

    for start in range(n):
        visit((start,))
    basis = {}
    others = []
    for cycle in cycles:
        ids = [i for i in chords if cycle[i]]
        assert ids
        if len(ids) == 1:
            i = ids[0]
            assert i not in basis
            basis[i] = tuple(cycle[i] * x for x in cycle)
        else:
            others.append(cycle)
    assert set(chords) == set(basis)
    return adj, tuple(chords), tuple(basis[i] for i in chords), tuple(others)


def direct(adj, jumps: Vector, alphabet: Vector, basis: Periods) -> set[Periods]:
    """Integrate each signed edge assignment and record every feasible period."""
    result = set()
    for steps in product(*[(-a, a) if a else (0,) for a in jumps]):
        heights = {}
        consistent = True
        for root in range(len(adj)):
            if root in heights:
                continue
            heights[root] = 0
            stack = [root]
            while stack and consistent:
                u = stack.pop()
                for v, i, direction in adj[u]:
                    h = heights[u] + direction * steps[i]
                    if v not in heights:
                        heights[v] = h
                        stack.append(v)
                    elif heights[v] != h:
                        consistent = False
                        break
            if not consistent:
                break
        if consistent:
            result.add(
                tuple(
                    tuple(
                        sum(c * (s // a) for c, s in zip(cycle, steps) if abs(s) == a)
                        for a in alphabet
                    )
                    for cycle in basis
                )
            )
    return result


def allowed(cycle: Vector, jumps: Vector, alphabet: Vector) -> set[Vector]:
    counts = Counter(a for c, a in zip(cycle, jumps) if c)
    return {
        p
        for p in product(*(range(-counts[a], counts[a] + 1, 2) for a in alphabet))
        if sum(x * a for x, a in zip(p, alphabet)) == 0
    }


def reconstruct(adj, edges, jumps, alphabet, chords, periods):
    """Solve integer difference bounds in each coordinate after fixing parity."""
    heights = [0] * len(adj)
    for j, a in enumerate(alphabet):
        w = [0] * len(edges)
        for i, period in zip(chords, periods):
            w[i] = period[j]
        parity = {}
        for root in range(len(adj)):
            if root in parity:
                continue
            parity[root] = 0
            stack = [root]
            while stack:
                u = stack.pop()
                for v, i, _ in adj[u]:
                    bit = (parity[u] + (jumps[i] == a) - w[i]) % 2
                    if v not in parity:
                        parity[v] = bit
                        stack.append(v)
                    assert parity[v] == bit

        # X = parity + 2t. Each arc (u,v,b) means t[v] <= t[u] + b.
        arcs = []
        for i, (u, v) in enumerate(edges):
            r = int(jumps[i] == a)
            d = parity[v] - parity[u] + w[i]
            assert (r - d) % 2 == 0
            arcs.extend(((u, v, (r - d) // 2), (v, u, (r + d) // 2)))
        t = [0] * len(adj)
        for _ in range(len(adj) - 1):
            for u, v, b in arcs:
                t[v] = min(t[v], t[u] + b)
        x = [parity[v] + 2 * t[v] for v in range(len(adj))]
        for i, (u, v) in enumerate(edges):
            assert abs(x[v] - x[u] + w[i]) == int(jumps[i] == a)
        for v in range(len(adj)):
            heights[v] += a * x[v]
    assert all(abs(heights[v] - heights[u]) == w for (u, v), w in zip(edges, jumps))
    return tuple(heights)


def check(n, edges, jumps, stats):
    adj, chords, basis, others = topology(n, edges)
    alphabet = tuple(sorted(set(jumps) - {0}))
    tables = [allowed(c, jumps, alphabet) for c in basis]
    extra = [(tuple(c[i] for i in chords), allowed(c, jumps, alphabet)) for c in others]
    feasible = set()
    for p in product(*tables):
        stats["basis_candidates"] += 1
        # A cycle's integral coefficients in the basis are its chord signs.
        for coeff, target in extra:
            value = tuple(
                sum(d * x[j] for d, x in zip(coeff, p)) for j in range(len(alphabet))
            )
            if value not in target:
                break
        else:
            heights = reconstruct(adj, edges, jumps, alphabet, chords, p)
            # The constructed lift must have the prescribed period on each chord.
            steps = [heights[v] - heights[u] for u, v in edges]
            for cycle, period in zip(basis, p):
                for j, a in enumerate(alphabet):
                    assert (
                        sum(c * (s // a) for c, s in zip(cycle, steps) if abs(s) == a)
                        == period[j]
                    )
            feasible.add(p)
    assert feasible == direct(adj, jumps, alphabet, basis), (edges, jumps)
    local = all(tables) and all(table for _, table in extra)
    stats["graphs"] += 1
    stats["all_cycles_separately"] += int(local)
    stats["global"] += int(bool(feasible))
    stats["reconstructed_period_maps"] += len(feasible)
    return local, bool(feasible)


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    four, random_cases, theta = Counter(), Counter(), Counter()
    pairs = tuple(combinations(range(4), 2))
    for labels in product(range(-1, 4), repeat=len(pairs)):
        edges = tuple(e for e, a in zip(pairs, labels) if a >= 0)
        check(4, edges, tuple(a for a in labels if a >= 0), four)

    rng = Random(1137)
    for _ in range(512):
        n = rng.randrange(5, 8)
        pairs = tuple(combinations(range(n), 2))
        edges = tuple(
            (u, v) if rng.randrange(2) else (v, u)
            for u, v in rng.sample(pairs, rng.randrange(5, 11))
        )
        jumps = tuple(rng.randrange(5) for _ in edges)
        check(n, edges, jumps, random_cases)

    edges = ((0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1))
    weights = (128, 128, 130, 130, 129, 129, 129, 131)
    rejected = []
    for word in product("EZ", repeat=8):
        jumps = tuple(w if c == "E" else 0 for w, c in zip(weights, word))
        local, global_ok = check(7, edges, jumps, theta)
        if local and not global_ok:
            rejected.append("".join(word))
    assert rejected == ["EEEEEEEE"] and theta["global"] == 16
    report = {
        "four_vertices": four,
        "random_seed_1137": random_cases,
        "theta": theta,
        "theta_local_only": rejected,
    }
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
