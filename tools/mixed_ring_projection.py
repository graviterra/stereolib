"""Infer a stereo relation from a carbon ring marked by one triple bond.

Inputs are xy positions, bonds [atom, atom, order] in any order, the
coordinate scale and component error. A single triple bond orients the
cycle by its nearer feature. Sites are methyl-bearing CH centres followed
by double-bond runs in that traversal. Geometric signs are certified for
ideal planar odd cores and perpendicular even cores. Only strict local
sequence comparisons are supported. An arbitrary input gives an upper
bound. The companion construction supplies existence certificates.

The search and the number of surviving assignments can be exponential.
"""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from pathlib import Path

from exact_cover import read_json
from polyene_projection import difference, dot, magnitude, multiply, oriented, total


@dataclass
class Backbone:
    ring: list
    edges: list
    hands: list
    cores: list


def backbone(n, bonds):
    if type(bonds) is not list or len(bonds) != n:
        raise ValueError("expected one cycle with methyl substituents")
    adj = [{} for _ in range(n)]
    marker = []
    for edge in bonds:
        if (
            type(edge) is not list
            or len(edge) != 3
            or any(type(i) is not int for i in edge)
        ):
            raise ValueError("expected [atom,atom,order] with integers")
        i, j, k = edge
        if (
            i == j
            or min(i, j) < 0
            or max(i, j) >= n
            or k not in (1, 2, 3)
            or j in adj[i]
        ):
            raise ValueError("invalid or repeated bond")
        adj[i][j] = adj[j][i] = k
        if k == 3:
            marker.extend([i, j])
    if len(marker) != 2:
        raise ValueError("expected a single alkyne marker")
    leaves = {i for i, a in enumerate(adj) if len(a) == 1}
    for i, a in enumerate(adj):
        if i in leaves:
            if list(a.values()) != [1]:
                raise ValueError("only methyl branches supported")
        elif (
            len(a.keys() - leaves) != 2
            or len(a) > 3
            or sum(a.values()) > 4
            or (len(a) == 3 and sum(a.values()) != 3)
        ):
            raise ValueError("unsupported carbon environment")

    def walk(a, b):
        order = [a, b]
        seen = {a, b}
        while True:
            following = (adj[b].keys() - leaves) - {a}
            if len(following) != 1:
                raise ValueError("broken perimeter")
            a, b = b, next(iter(following))
            if b in seen:
                if b != order[0] or len(seen) + len(leaves) != n:
                    raise ValueError("disconnected perimeter")
                return order
            seen.add(b)
            order.append(b)

    def event(i):
        return len(adj[i]) == 3 or max(adj[i].values()) > 1

    directions = [walk(*marker), walk(*marker[::-1])]
    near = [
        next((j for j in range(2, len(row)) if event(row[j])), n) for row in directions
    ]
    if near[0] == near[1]:
        raise ValueError("orientation not separated by the first feature")
    ring = directions[int(near[1] < near[0])]
    m = len(ring)
    edges = [(i, j, adj[i][j]) for i, j in zip(ring, ring[1:] + ring[:1], strict=True)]
    hands = []
    cores = []
    for j, i in enumerate(ring):
        if len(adj[i]) == 3:
            # Each path follows CH2 until the first substituted carbon
            # or multiple bond. Then C,C,H (or C,C,C) beats C,H,H.
            left, right = (
                next(t for t in range(1, m) if event(ring[(j + s * t) % m]))
                for s in (-1, 1)
            )
            if left == right or min(left, right) < 2:
                raise ValueError("a deeper ring priority comparison is needed")
            branch = next(iter(adj[i].keys() & leaves))
            hands.append((j, len(edges), left < right))
            edges.append((i, branch, 1))
        if edges[j][2] == 2 and edges[j - 1][2] != 2:
            q = j + 1
            while q < m and edges[q][2] == 2:
                q += 1
            if q == m or j < 2 or edges[j - 1][2] != 1 or edges[q][2] != 1:
                raise ValueError("nonisolated double bond run")
            cores.append((j, q))
    return Backbone(ring, edges, hands, cores)


def cross(a, b):
    return [
        total(
            [multiply(a[i - 2], b[i - 1]), oriented(multiply(a[i - 1], b[i - 2]), -1)]
        )
        for i in range(3)
    ]


def polarity(value):
    if value[0] > 0:
        return 1
    if value[1] < 0:
        return -1
    raise ValueError("descriptor sign is unresolved at this precision")


def readings(graph, steps):
    result = []

    def neg(v):
        return [oriented(x, -1) for x in v]

    for i, j, previous in graph.hands:
        a, b = neg(steps[i - 1]), steps[i]
        if not previous:
            a, b = b, a
        sign = polarity(dot(cross(a, b), steps[j]))
        result.append("R" if sign < 0 else "S")
    for i, j in graph.cores:
        u, v = neg(steps[i - 1]), steps[j]
        axis = steps[i]
        if (j - i) % 2:
            sign = polarity(dot(cross(axis, u), cross(axis, v)))
            result.append("Z" if sign > 0 else "E")
        else:
            sign = polarity(dot(axis, cross(u, v)))
            result.append("P" if sign > 0 else "M")
    return "".join(result)


def observations(data):
    if type(data) is not dict or set(data) != {
        "bonds",
        "xy",
        "units_per_angstrom",
        "error",
    }:
        raise ValueError("expected bonds, xy, units_per_angstrom and error")
    p, scale, eps = data["xy"], data["units_per_angstrom"], data["error"]
    if (
        type(scale) is not int
        or scale <= 0
        or scale % 100
        or type(eps) is not int
        or eps < 0
        or type(p) is not list
        or any(
            type(q) is not list or len(q) != 2 or any(type(a) is not int for a in q)
            for q in p
        )
    ):
        raise ValueError("invalid coordinate observation")
    graph = backbone(len(p), data["bonds"])
    units = scale // 100
    sp = set(graph.ring[:2])
    lengths = []
    planar = []
    heights = []
    incident = defaultdict(list)
    for e, (i, j, k) in enumerate(graph.edges):
        length = units * (
            120 if k == 3 else 134 if k == 2 else 149 if i in sp or j in sp else 150
        )
        step = difference(p[i], p[j], 2 * eps)
        planar.append(step)
        heights.append(magnitude(step, length))
        lengths.append(length)
        incident[i].append((e, 1))
        incident[j].append((e, -1))
    slopes = {k for k, (lo, hi) in enumerate(heights) if lo * 100000 > scale}
    links = defaultdict(list)
    for group in incident.values():
        for (i, a), (j, b) in combinations(group, 2):
            if i not in slopes or j not in slopes:
                continue
            orders = graph.edges[i][2], graph.edges[j][2]
            den = 1 if 3 in orders or orders == (2, 2) else 2 if 2 in orders else 3
            want = -a * b * lengths[i] * lengths[j]
            lo, hi = dot(planar[i], planar[j])
            band = (want - den * hi, want - den * lo)
            z = multiply(heights[i], heights[j])
            options = []
            for s in (1, -1):
                l, r = oriented(z, s)
                if max(band[0], den * l) <= min(band[1], den * r):
                    options.append(s)
            if len(options) != 1:
                raise ValueError("inconsistent or ambiguous angle product")
            links[i].append((j, options[0]))
            links[j].append((i, options[0]))

    components = []
    phase = {}
    for k in sorted(slopes):
        if k in phase:
            continue
        label = len(components)
        phase[k] = (label, 1)
        block = [k]
        for e in block:
            for j, s in links[e]:
                new = (label, s * phase[e][1])
                if j in phase:
                    if phase[j] != new:
                        raise ValueError("inconsistent slope product cycle")
                else:
                    phase[j] = new
                    block.append(j)
        components.append(
            total(
                oriented(heights[e], phase[e][1]) for e in block if e < len(graph.ring)
            )
        )
    drift = sum(
        hi for k, (_, hi) in enumerate(heights[: len(graph.ring)]) if k not in slopes
    )
    return graph, planar, heights, phase, components, drift


def signings(rows, drift):
    """Use twice the centres. Total uncertainty is sign independent."""
    terms = sorted((abs(lo + hi), i) for i, (lo, hi) in enumerate(rows))
    bounds = [2 * drift + sum(hi - lo for lo, hi in rows)]
    for a, _ in terms:
        bounds.append(bounds[-1] + a)
    stack = [(len(terms), 0, 0)]
    while stack:
        k, z, bits = stack.pop()
        if abs(z) > bounds[k]:
            continue
        if not k:
            yield [1 if bits >> i & 1 else -1 for i in range(len(rows))]
            continue
        _, i = terms[k - 1]
        weight = sum(rows[i])
        stack.extend(((k - 1, z + weight, bits | 1 << i), (k - 1, z - weight, bits)))


def report(data):
    graph, p, z, phase, components, drift = observations(data)
    counts = Counter()
    for signs in signings(components, drift):
        steps = []
        for i, point in enumerate(p):
            if i in phase:
                j, b = phase[i]
                depth = oriented(z[i], signs[j] * b)
            else:
                depth = (-z[i][1], z[i][1])
            steps.append([*point, depth])
        counts[readings(graph, steps)] += 1
    return {
        "components": len(components),
        "candidate_sign_counts": dict(sorted(counts.items())),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    print(json.dumps(report(read_json(parser.parse_args().input)), indent=2))
