#!/usr/bin/env python3
"""Realize a complete E/Z table by positive integer jumps on a given graph.

Read {"n": vertex_count, "edges": [[u,v],...], "feasible": [true,...]}.
Entry a requests E precisely on edges whose zero-based bits are set in a.
Output one witness, or null if no positive real jump magnitudes work.
Omit both n and edges to search over all homogeneous linear systems.
In that mode the result is one integer equation, allowing zero entries.
The model counts signed scalar jumps, with a common potential on vertices.
Intended for small instances. After reading the graph, worst-case cost
is quasipolynomial in the explicit table length.
"""

from __future__ import annotations

import argparse
import json
import sys
from itertools import product
from math import gcd

if __package__:
    from .ring_overlap import dfs_bags
    from .ring_support_counts import recover
else:
    from ring_overlap import dfs_bags
    from ring_support_counts import recover

Vector = tuple[int, ...]


def _normalize(row: Vector) -> Vector:
    """Primitive integer vector with its first nonzero entry positive."""
    scale = gcd(*row)
    if not scale:
        return row
    if next(x for x in row if x) < 0:
        scale = -scale
    return tuple(x // scale for x in row)


def _restrict(basis: list[Vector], form: Vector) -> list[Vector]:
    """Intersect the rational span of the current basis with one kernel."""
    values = [sum(x * y for x, y in zip(b, form, strict=True)) for b in basis]
    pivot = next((j for j, t in enumerate(values) if t), None)
    if pivot is None:
        return basis
    out = []
    for i, b in enumerate(basis):
        if i != pivot:
            out.append(
                _normalize(
                    tuple(
                        values[pivot] * x - values[i] * y
                        for x, y in zip(b, basis[pivot], strict=True)
                    )
                )
            )
    return out


def _forest(m: int, primitives: list[int]) -> list[tuple[Vector, list[int]]]:
    """Switch all spanning-forest incidences positive. Enumerate the chords."""
    parent = list(range(m + len(primitives)))

    def root(i: int) -> int:
        while parent[i] != i:
            parent[i] = parent[parent[i]]
            i = parent[i]
        return i

    result = []
    for k, mask in enumerate(primitives):
        row = [0] * m
        chords = []
        for j in range(m):
            if not mask & (1 << j):
                continue
            u, v = root(m + k), root(j)
            if u == v:
                chords.append(j)
            else:
                parent[u] = v
                row[j] = 1
        result.append((tuple(row), chords))
    return result


def _extensions(
    basis: list[Vector],
    tree: Vector,
    chords: list[int],
    cycles: list[tuple[tuple[int, int], ...]],
) -> list[list[Vector]]:
    """A forced signing covers this support on the entire current span."""
    options = []
    x = list(tree)
    for signs in product((1, -1), repeat=len(chords)):
        for j, s in zip(chords, signs, strict=True):
            x[j] = s
        sub = basis
        for walk in cycles:
            row = [0] * len(x)
            for j, d in walk:
                row[j] += d * x[j]
            sub = _restrict(sub, tuple(row))
        if len(sub) == len(basis):
            return [basis]
        if sub and all(any(column) for column in zip(*sub, strict=True)):
            options.append(sub)
    return options


def _avoid(forms: set[Vector], cols: list[Vector], dimension: int) -> list[int]:
    """Pick integral coefficients outside finitely many proper hyperplanes."""
    blocked: list[list[Vector]] = [[] for _ in range(dimension)]
    for row in forms:
        last = max(j for j, x in enumerate(row) if x)
        blocked[last].append(row)
    coeffs = []
    for k, bucket in enumerate(blocked):
        bad = set()
        for row in bucket:
            rhs = -sum(row[i] * c for i, c in enumerate(coeffs))
            q, rem = divmod(rhs, row[k])
            if not rem:
                bad.add(q)
        coeffs.append(next(t for t in range(len(bad) + 1) if t not in bad))
    return [abs(sum(c * x for c, x in zip(coeffs, col, strict=True))) for col in cols]


def _witness(
    cycles: list[tuple[tuple[int, int], ...]],
    feasible: list[bool],
    basis: list[Vector],
    m: int,
) -> list[int] | None:
    # In the chosen basis each edge magnitude must be nonzero.
    cols = [tuple(b[j] for b in basis) for j in range(m)]
    if any(not any(col) for col in cols):
        return None
    forms = {_normalize(col) for col in cols}
    for mask, allowed in enumerate(feasible):
        if allowed:
            continue
        active = [j for j in range(m) if mask & (1 << j)]
        # Test one representative from each reversal pair.
        for tail in product((1, -1), repeat=len(active) - 1):
            x = dict(zip(active, (1, *tail), strict=True))
            for walk in cycles:
                form = tuple(
                    sum(d * x.get(j, 0) * b[j] for j, d in walk) for b in basis
                )
                if any(form):
                    forms.add(_normalize(form))
                    break
            else:
                # Every parameter choice would close this forbidden signing.
                return None
    return _avoid(forms, cols, len(basis))


def realize(
    n: int, edges: list[tuple[int, int]], feasible: list[bool]
) -> list[int] | None:
    """Find positive magnitudes for all words at once, or rule them out."""
    if not isinstance(edges, list) or any(
        not isinstance(e, (tuple, list)) or len(e) != 2 for e in edges
    ):
        raise ValueError("edges must be a list of vertex pairs")
    if (
        type(n) is not int
        or n < 0
        or any(type(i) is not int or not 0 <= i < n for edge in edges for i in edge)
    ):
        raise ValueError("expected nonnegative vertex count and valid endpoint indices")
    # Isolated vertices do not enter any closure equation.
    ids = {u: i for i, u in enumerate(sorted({j for edge in edges for j in edge}))}
    compact = [(ids[u], ids[v]) for u, v in edges]
    cycles = [b.walk for b in dfs_bags(len(ids), compact) if b.closed]
    m = len(edges)
    if (
        not isinstance(feasible, list)
        or len(feasible) != 1 << m
        or not all(type(bit) is bool for bit in feasible)
    ):
        raise ValueError("expected a boolean for every edge subset")
    try:
        counts = recover(feasible)
    except ValueError:
        return None
    primitives = [a for a, c in enumerate(counts) if c == 2]
    identity = [tuple(int(i == j) for j in range(m)) for i in range(m)]
    templates = _forest(m, primitives)
    # Only a strict decrease of dimension can cause a branch.
    stack = [(0, identity)]
    while stack:
        k, basis = stack.pop()
        if k == len(templates):
            answer = _witness(cycles, feasible, basis, m)
            if answer is not None:
                return answer
            continue
        tree, chords = templates[k]
        for sub in reversed(_extensions(basis, tree, chords, cycles)):
            stack.append((k + 1, sub))
    return None


def equation(feasible: list[bool]) -> list[int] | None:
    """One nonnegative integer row for the language, or no real linear system."""
    if (
        not isinstance(feasible, list)
        or not feasible
        or len(feasible) & (len(feasible) - 1)
        or not all(type(bit) is bool for bit in feasible)
    ):
        raise ValueError("expected a Boolean list of power-of-two length")
    m = len(feasible).bit_length() - 1
    free = [feasible[1 << j] for j in range(m)]
    # Singleton supports force zero columns. Represent those by bridges.
    length = free.count(False)
    edges = []
    cycle, vertex = 0, max(1, length)
    for bridge in free:
        if bridge:
            edges.append((0, vertex))
            vertex += 1
        else:
            edges.append((cycle, (cycle + 1) % length))
            cycle += 1
    weights = realize(vertex, edges, feasible)
    if weights is None:
        return None
    return [0 if b else w for b, w in zip(free, weights, strict=True)]


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    try:
        data = json.load(sys.stdin)
        if not isinstance(data, dict) or "feasible" not in data:
            raise ValueError("expected a feasible table")
        if set(data) == {"feasible"}:
            row = equation(data["feasible"])
            print(json.dumps({"realizable": row is not None, "equation": row}))
            return
        if not {"n", "edges"} <= data.keys():
            raise ValueError("specify both n and edges, or feasible alone")
        weights = realize(data["n"], data["edges"], data["feasible"])
    except (ValueError, RecursionError) as exc:
        parser.error(str(exc))
    print(json.dumps({"realizable": weights is not None, "jumps": weights}))


if __name__ == "__main__":
    main()
