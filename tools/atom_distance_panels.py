"""Ordinary atom distances for distinguishing all lifts in all views.

Input: {"vertices": n, "edges": [[i,j], ...]} with zero-based atom labels.
Bonds and all incident angles are known. At generic coordinates in 3D,
extra distances have to make the graph square four-connected (or complete
at small orders). A cut test and an endpoint packing certify a proposed
list. A construction attains the optimum for the stated O-linked sugar
networks. The exact fallback for other graphs can be exponential.

The graph certificate is generic. Use separate geometric checks for a
particular coordinate input, especially at high symmetry.
"""

import argparse
import json
from dataclasses import dataclass
from itertools import combinations, pairwise
from pathlib import Path

from exact_cover import read_json
from stereo_all_views import bits


def adjacency(n, edges):
    if type(n) is not int or n < 1 or type(edges) is not list:
        raise ValueError("positive vertex count and a list of pairs required")
    adj = [0] * n
    for edge in edges:
        if type(edge) not in (list, tuple) or len(edge) != 2:
            raise ValueError("expected vertex pairs")
        if any(type(i) is not int or not 0 <= i < n for i in edge):
            raise ValueError("invalid vertex")
        a, b = edge
        if a == b or adj[a] >> b & 1:
            raise ValueError("loop or duplicate pair")
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return adj


def neighbours(adj, mask):
    result = 0
    for i in bits(mask):
        result |= adj[i]
    return result & ~mask


def order(adj):
    """Depth-first preorder keeps both shores of any bridge cyclic intervals."""
    visit = [0]
    seen = 0
    sequence = []
    while visit:
        i = visit.pop()
        if seen >> i & 1:
            continue
        seen |= 1 << i
        sequence.append(i)
        visit.extend(bits(adj[i] & ~seen))
    if len(sequence) != len(adj):
        raise ValueError("bond graph must be connected")
    return sequence


def articulations(adj):
    """Components of G-x for all cut vertices in one iterative DFS.

    A child's subtree detaches precisely when it has no edge to a strict
    ancestor of its parent. Keep these subtrees as atom masks.
    """
    n = len(adj)
    tin = [-1] * n
    low = [0] * n
    parent = [-1] * n
    subtree = [1 << i for i in range(n)]
    detached = [[] for _ in adj]
    tin[0] = 0
    clock = 1
    stack = [(0, bits(adj[0]))]
    while stack:
        x, children = stack[-1]
        y = next(children, None)
        if y is not None:
            if tin[y] < 0:
                parent[y] = x
                tin[y] = low[y] = clock
                clock += 1
                stack.append((y, bits(adj[y])))
            elif y != parent[x]:
                low[x] = min(low[x], tin[y])
        else:
            stack.pop()
            if parent[x] != -1:
                p = parent[x]
                subtree[p] |= subtree[x]
                low[p] = min(low[p], low[x])
                if low[x] >= tin[p]:
                    detached[p].append(subtree[x])
    if clock != n:
        raise ValueError("bond graph must be connected")
    for x, components in enumerate(detached):
        if not components:
            continue
        rest = ((1 << n) - 1) ^ (1 << x) ^ sum(components)
        if rest:
            components.append(rest)
        if len(components) > 1:
            yield x, [(part, (part & adj[x]).bit_count()) for part in components]


@dataclass(frozen=True)
class Demand:
    shore: int
    targets: int
    count: int

    def met(self, extra):
        return (neighbours(extra, self.shore) & self.targets).bit_count() >= self.count


def demands(adj):
    """Each small separator leaves a shore attached through just one atom.

    Enumerate the complementary components at that atom, which together
    use at most two of its neighbours. The target atoms are the ones
    deeper inside those components than that first layer.
    """
    full = (1 << len(adj)) - 1
    result = set()
    for x, parts in articulations(adj):
        light = [part for part, k in parts if k == 1]

        def choices(parts, light):
            yield from (part for part, k in parts if k <= 2)
            if len(parts) >= 3:
                for a, b in combinations(light, 2):
                    yield a | b

        for side in choices(parts, light):
            targets = side & ~adj[x]
            if targets:
                count = min(3 - (side & adj[x]).bit_count(), targets.bit_count())
                result.add(Demand(full ^ side ^ (1 << x), targets, count))
    return sorted(
        result, key=lambda d: (d.shore.bit_count(), -d.count, d.shore, d.targets)
    )


def packing(requirements):
    """Disjoint shores charge their required number of chord endpoints."""
    occupied = 0
    chosen = []
    for d in requirements:
        if not occupied & d.shore:
            chosen.append(d)
            occupied |= d.shore
    return chosen


def weight(pack):
    return (sum(d.count for d in pack) + 1) // 2


def leaf_lists(adj, sequence):
    """Try both hydrogen conventions. Neither requires an atom type."""
    singles, doubles, twins = [], [], []
    for i in sequence:
        if adj[i].bit_count() == 1:
            parent = adj[i].bit_length() - 1
            degree = adj[parent].bit_count()
            if degree == 3:
                singles.append(i)
            if degree == 2:
                doubles.append(i)
        elif adj[i].bit_count() == 4:
            leaves = [j for j in bits(adj[i]) if adj[j].bit_count() == 1]
            if len(leaves) == 2:
                twins.append(leaves[0])
    if len(singles) >= 2:
        if len(singles) % 2:
            doubles.append(singles.pop())
        h = len(singles) // 2
        path = [singles[0], *doubles, singles[h]]
        yield list(pairwise(path)) + list(
            zip(singles[1:h], singles[h + 1 :], strict=True)
        )
    if len(doubles) >= 3:
        pairs = list(zip(doubles, doubles[1:] + doubles[:1], strict=True))
        pairs.extend(zip(twins[::2], twins[1::2]))
        if len(twins) == 1:
            parent = adj[twins[0]].bit_length() - 1
            mate = next((j for j in doubles if not adj[j] & adj[parent]), None)
            if mate is None:
                return
            pairs.append((twins[0], mate))
        elif len(twins) % 2:
            pairs.append((twins[-1], twins[0]))
        yield pairs


def candidate_pairs(adj):
    return [
        (a, b)
        for a, b in combinations(range(len(adj)), 2)
        if not (adj[a] >> b & 1 or adj[a] & adj[b])
    ]


def graph_constraints(reqs, pairs):
    """Two distinct targets are required iff every single omission is covered."""
    for d in reqs:
        for omitted in bits(d.targets) if d.count == 2 else [None]:
            target = d.targets if omitted is None else d.targets ^ (1 << omitted)
            yield sum(
                1 << i
                for i, (a, b) in enumerate(pairs)
                if (d.shore >> a & 1 and target >> b & 1)
                or (d.shore >> b & 1 and target >> a & 1)
            )


def optimal(reqs, pairs):
    from stereo_all_views import panel

    rows = set(reqs)
    if 0 in rows:
        raise ArithmeticError("an ambiguity has no separating distance")
    keep = panel(rows)
    return [pairs[i] for i in bits(keep)]


def normalized(pairs):
    return sorted(tuple(sorted(pair)) for pair in pairs)


def satisfies(adj, reqs, pairs):
    try:
        extra = adjacency(len(adj), pairs)
    except ValueError:
        return False
    return all(not (adj[a] >> b & 1 or adj[a] & adj[b]) for a, b in pairs) and all(
        d.met(extra) for d in reqs
    )


def graph_design(adj):
    sequence = order(adj)
    reqs = demands(adj)
    pack = packing(reqs)
    lower = weight(pack)
    if lower == 0:
        return [], reqs, pack
    for pairs in leaf_lists(adj, sequence):
        if len(pairs) == lower and satisfies(adj, reqs, pairs):
            return normalized(pairs), reqs, pack
    candidates = candidate_pairs(adj)
    pairs = optimal(graph_constraints(reqs, candidates), candidates)
    if not satisfies(adj, reqs, pairs) or len(pairs) < lower:
        raise ArithmeticError("graph certificate failed")
    return pairs, reqs, pack


def render(pack, reqs, pairs):
    return {
        "minimum": len(pairs),
        "pairs": pairs,
        "requirements": len(reqs),
        "endpoint_lower_bound": weight(pack),
        "endpoint_packing": [
            {"shore": list(bits(d.shore)), "endpoints": d.count} for d in pack
        ],
    }


def bond_graph(data):
    if type(data) is not dict or set(data) != {"vertices", "edges"}:
        raise ValueError("expected vertices and edges")
    n, edges = data["vertices"], data["edges"]
    if type(n) is not int or type(edges) is not list or n > len(edges) + 1:
        raise ValueError("insufficient edges for a connected graph")
    return adjacency(n, edges)


def graph(data):
    adj = bond_graph(data)
    pairs, reqs, pack = graph_design(adj)
    return {"scope": "generic", **render(pack, reqs, pairs)}


def independent_span(xyz, cut, left, right):
    """Can we flatten the cut, leaving one atom on each side off-level?"""
    from stereo_all_views import ZERO, cross, dot, sub

    k = next(bits(cut))
    axis = ZERO
    for i in bits(cut):
        v = sub(xyz[i], xyz[k])
        if v != ZERO:
            axis = v
            break
    normal = ZERO
    for i in bits(cut):
        normal = cross(axis, sub(xyz[i], xyz[k]))
        if normal != ZERO:
            break

    def outside(i):
        v = sub(xyz[i], xyz[k])
        if normal != ZERO:
            return dot(normal, v) != 0
        if axis != ZERO:
            return cross(axis, v) != ZERO
        return v != ZERO

    return all(any(map(outside, bits(side))) for side in [left, right])


def guaranteed(fw, d):
    """For every possible set of too few targets, test a shore reflection."""
    cut = ((1 << len(fw.xyz)) - 1) ^ d.shore ^ d.targets
    for i in range(d.count):
        for chosen in combinations(bits(d.targets), i):
            added = sum(1 << j for j in chosen)
            if not independent_span(fw.xyz, cut | added, d.shore, d.targets ^ added):
                return False
    return True


def line_constraints(p, q, pairs):
    """Emit distances separating a pair generically, then at each extra tie."""
    from stereo_all_views import canonical

    px, py, qx, qy = ((0, *r) for r in (*p, *q))
    generic = 0
    lost = {}
    for i, (a, b) in enumerate(pairs):
        r = px[a] - px[b], py[a] - py[b]
        s = qx[a] - qx[b], qy[a] - qy[b]
        if r == (0, 0) or s == (0, 0):
            continue
        generic |= 1 << i
        for u, v in (r, s):
            key = canonical((v, -u))
            lost[key] = lost.get(key, 0) | (1 << i)
    yield generic
    for (a, b), excluded in lost.items():
        if any(a * x + b * y for x, y in zip(px, py, strict=True)) and any(
            a * x + b * y for x, y in zip(qx, qy, strict=True)
        ):
            yield generic ^ excluded


def constraints(fw, families, pairs):
    lines, points = families
    for p, q in lines:
        yield from line_constraints(p, q, pairs)
    for axis, flips in points:
        heights = [fw.lift(axis, m) for m in flips]
        for x, y in combinations(heights, 2):
            yield sum(
                1 << i
                for i, (a, b) in enumerate(pairs)
                if abs(x[b] - x[a]) != abs(y[b] - y[a])
            )


def geometric(data):
    from stereo_all_views import Framework
    from view_centroid_distances import families

    fw = Framework(data)
    adj = adjacency(len(fw.xyz), fw.edges)
    reqs = demands(adj)
    pack = packing([d for d in packing(reqs) if guaranteed(fw, d)])
    tests = families(fw, False)
    pairs = None
    for choice in leaf_lists(adj, order(adj)):
        if (
            len(choice) == weight(pack)
            and satisfies(adj, reqs, choice)
            and all(constraints(fw, tests, choice))
        ):
            pairs = normalized(choice)
            break
    if pairs is None:
        candidates = candidate_pairs(adj)
        pairs = optimal(constraints(fw, tests, candidates), candidates)
    if len(pairs) < weight(pack):
        raise ArithmeticError("geometric lower bound failed")
    return {
        "scope": "given_coordinates",
        "line_pairs": len(tests[0]),
        "point_pairs": sum(len(fs) * (len(fs) - 1) // 2 for _, fs in tests[1]),
        **render(pack, reqs, pairs),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    data = read_json(args.input)
    print(
        json.dumps(
            geometric(data) if type(data) is dict and "xyz" in data else graph(data),
            indent=2,
        )
    )
