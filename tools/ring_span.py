"""Complete a supplied ring span with minimum total added length.

The graph is simple, undirected and unweighted. Rings are simple cycles,
listed without repeating the start vertex. Their edge vectors are added
over GF(2). Input rings may be dependent or repeated and stay unchanged.

Use a breadth-first tree at every root and collect the fundamental cycles
of its non-tree edges (Horton candidates). For any simple cycle C, root a
tree at a vertex of C. XOR the fundamental cycles of its edges, counting
tree edges as zero. Root paths cancel in pairs, leaving C. For each edge
uv of C, the two arcs of C minus uv from the root to u and v bound the
two tree distances, so its fundamental cycle has length at most len(C).
Thus at every length threshold the candidates span all cycles through
that length. This remains true modulo the supplied span. Greedy extension
in length order attains every threshold rank, hence minimum added length.

The CLI takes a JSON object with fields n, edges and rings. With
--paired-paths, use an empty input list of rings and compute how many
independent route choices in a lifted minimum basis must agree.
"""

import argparse
import json
from collections import defaultdict, deque
from pathlib import Path


def _iterable(values, name):
    try:
        if isinstance(values, (str, bytes, dict)):
            raise TypeError
        return iter(values)
    except TypeError as exc:
        raise ValueError(f"expected an iterable of {name}") from exc


def _vertices(values, n):
    vertices = tuple(_iterable(values, "vertices"))
    if any(type(v) is not int or not 0 <= v < n for v in vertices):
        raise ValueError("vertices must be integers in range(n)")
    return vertices


def _graph(n, edges):
    pairs = set()
    for edge in _iterable(edges, "edges"):
        ends = _vertices(edge, n)
        if len(ends) != 2 or ends[0] == ends[1]:
            raise ValueError("an edge needs two distinct endpoints")
        u, v = sorted(ends)
        if (u, v) in pairs:
            raise ValueError("duplicate undirected edge")
        pairs.add((u, v))
    ordered = sorted(pairs)
    adjacent = defaultdict(dict)
    for i, (u, v) in enumerate(ordered):
        adjacent[u][v] = adjacent[v][u] = 1 << i
    return ordered, adjacent


def _ring_mask(ring, n, adjacent):
    vertices = _vertices(ring, n)
    if len(vertices) < 3 or len(set(vertices)) != len(vertices):
        raise ValueError("a ring needs at least three vertices with no repetitions")
    mask = 0
    for i, v in enumerate(vertices):
        u = vertices[i - 1]
        if u not in adjacent or v not in adjacent[u]:
            raise ValueError(f"ring uses missing edge {u}-{v}")
        mask |= adjacent[u][v]
    return mask


def _insert(pivots, mask):
    while mask:
        p = mask.bit_length()
        if p not in pivots:
            pivots[p] = mask
            return True
        mask ^= pivots[p]
    return False


def _tree(adjacent, root):
    """Store root paths as edge masks. Sorted adjacency resolves distance ties."""
    paths = {root: 0}
    queue = deque([root])
    cycles = set()
    while queue:
        u = queue.popleft()
        for v, edge in adjacent[u].items():
            if v not in paths:
                paths[v] = paths[u] ^ edge
                queue.append(v)
            elif u < v:
                cycle = paths[u] ^ edge ^ paths[v]
                if cycle:
                    cycles.add(cycle)
    return paths.keys(), cycles


def _vertices_of_cycle(mask, ordered):
    """Canonical start and orientation for an unreduced fundamental cycle."""
    neighbors = defaultdict(list)
    while mask:
        bit = mask & -mask
        u, v = ordered[bit.bit_length() - 1]
        neighbors[u].append(v)
        neighbors[v].append(u)
        mask ^= bit
    start = min(neighbors)
    ring = [start, min(neighbors[start])]
    while len(ring) < len(neighbors):
        a, b = neighbors[ring[-1]]
        ring.append(a if b == ring[-2] else b)
    return ring


def complete(n, edges, rings):
    """Return cycle_rank, input_rank and a deterministic list of additions.

    Vertices are numbered 0 through n-1. Edge order and direction do not
    affect the result. Isolated vertices and disconnected graphs are allowed.
    """
    if type(n) is not int or n < 0:
        raise ValueError("expected a nonnegative integer vertex count")
    ordered, adjacent = _graph(n, edges)
    pivots = {}
    for ring in _iterable(rings, "rings"):
        _insert(pivots, _ring_mask(ring, n, adjacent))
    initial = len(pivots)
    # Isolated vertices cancel from |E| - |V| + number of components.
    rank = len(ordered) - len(adjacent)
    seen, candidates = set(), set()
    remaining = []
    for root in sorted(adjacent):
        if root not in seen:
            vertices, cycles = _tree(adjacent, root)
            seen.update(vertices)
            rank += 1
            if cycles:
                candidates.update(cycles)
                remaining.extend(v for v in vertices if v != root)
    additions = []
    if initial < rank:
        for root in remaining:
            candidates.update(_tree(adjacent, root)[1])
        for mask in sorted(candidates, key=lambda m: (m.bit_count(), m)):
            if _insert(pivots, mask):
                additions.append(_vertices_of_cycle(mask, ordered))
                if len(pivots) == rank:
                    break
    if len(pivots) != rank:
        raise ArithmeticError("fundamental cycles failed to span the cycle space")
    return {"cycle_rank": rank, "input_rank": initial, "additions": additions}


def paired_paths(n, edges):
    """Return binary exponents for equal-length paired routes on each edge.

    Every edge is replaced by two paths, internally disjoint from each
    other and the rest, all of the same length >= 2. For any fixed minimum
    basis downstairs, each edge occurrence in that basis has two lifts.
    Coherent lifts choose just once per nonbridge edge. The exponents do
    not depend on which minimum basis is returned.
    """
    basis = complete(n, edges, [])["additions"]
    seen = set()
    weight = 0
    for ring in basis:
        weight += len(ring)
        seen.update(tuple(sorted((ring[i - 1], v))) for i, v in enumerate(ring))
    return {
        "base_basis": basis,
        "lift_bits": weight,
        "coherent_bits": len(seen),
        "independent_equalities": weight - len(seen),
        "cactus": weight == len(seen),
    }


def _unique_object(pairs):
    data = dict(pairs)
    if len(data) != len(pairs):
        raise ValueError("repeated JSON object key")
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--paired-paths", action="store_true")
    args = parser.parse_args()
    try:
        data = json.loads(
            args.instance.read_text(encoding="utf-8"), object_pairs_hook=_unique_object
        )
        if not isinstance(data, dict) or set(data) != {"n", "edges", "rings"}:
            raise ValueError("expected fields n, edges and rings")
        if args.paired_paths:
            if data["rings"] != []:
                raise ValueError("paired-path comparison needs an empty ring list")
            result = paired_paths(data["n"], data["edges"])
        else:
            result = complete(**data)
        print(json.dumps(result, indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
