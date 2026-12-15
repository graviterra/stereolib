"""Exact checks for dense components in the ordinary subset graph.

The test scans finite graphs, constructs the sharp threshold and deficit
examples, and replays all seven single-difference partial ring families.
All scores are integers, with nonunit steps used to represent rationals.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations

from check_ring_marker_graph import paths, require, scores


def span_of(words):
    span = {0}
    for x in words:
        if x not in span:
            span |= {x ^ y for y in span}
    return span


def components(edges):
    for start in sorted(edges.keys() - set(edges.values())):
        route = [start]
        while route[-1] in edges:
            route.append(edges[route[-1]])
        yield route


def analyze(weights, route):
    """Group equal bit columns relative to the first observed word."""
    points = [x ^ route[0] for x in route]
    span = span_of(points)
    columns = defaultdict(int)
    for j, weight in enumerate(weights):
        bit = 1 << j
        column = sum((1 << i) for i, x in enumerate(points) if x & bit)
        if column:
            columns[column] += -weight if route[0] & bit else weight
    parity = sum(1 << i for i in range(1, len(route), 2))
    linear = parity in span_of(columns)
    return span, columns, linear


def verify_component(weights, step, route, values):
    span, columns, linear = analyze(weights, route)
    m = len(span)
    n = len(route)
    r = m.bit_length() - 1
    k = len(columns)
    context = (weights, step, route, columns)
    require(4 * n > 3 * m, context)
    require(k == r or (k == r + 1 and not linear), context)
    restricted = {values[v ^ route[0]] for v in span}
    require(len(restricted) == m, context)
    require(all((x - values[route[0]]) % step == 0 for x in restricted), context)
    check_mask = 0
    halves = 0
    for col, w in columns.items():
        require(2 * w % step == 0, context)
        if w % step:
            check_mask ^= col
            halves += 1
    require(check_mask == 0 and (halves == 0 if k == r else halves >= 3), context)
    if m - n == 1:
        require(r == 3 and not linear, context)
        require(
            sorted(abs(w) * 2 // step for w in columns.values()) == [3, 5, 6, 7],
            context,
        )
    if k == r:
        digits = sorted(abs(w) // step for w in columns.values())
        g = m - n
        require(g % 2 == 0, context)
        if g == 2:
            require(digits == [2, 3] + [2**j for j in range(2, r)], context)
        low = g // 2
        if not g or m >= 8 * r * (1 + low * (low - 1) // 2):
            require(sorted(w & -w for w in digits) == [2**j for j in range(r)], context)
            require(sum(digits) == m - 1 + g, context)
    return k - r, m - n


def scan():
    counts = Counter()
    for size in range(1, 7):
        for weights in combinations(range(1, 14), size):
            values = scores(weights)
            for step in range(1, sum(weights) + 1):
                graph = paths(values, step)
                if graph is None or not graph[0]:
                    continue
                counts["graphs"] += 1
                for route in components(graph[0]):
                    counts["components"] += 1
                    m = len(span_of(x ^ route[0] for x in route))
                    if 4 * len(route) <= 3 * m:
                        continue
                    extra, g = verify_component(weights, step, route, values)
                    counts["independent" if not extra else "one_check"] += 1
                    if g:
                        counts["dense_proper"] += 1
                    if g == 1:
                        counts["one_missing"] += 1
    require(
        counts["one_missing"] > 0 and counts["dense_proper"] > counts["one_missing"],
        counts,
    )
    return counts


def sharp():
    samples = []
    for weights, step, length, groups, linear in (
        ((7, 8, 9, 11, 14), 6, 6, 5, False),
        ((1, 2, 4, 8), 3, 6, 4, True),
        ((3, 5, 6, 7), 2, 7, 4, False),
    ):
        values = scores(weights)
        graph = paths(values, step)
        require(graph is not None, weights)
        route = max(components(graph[0]), key=len)
        span, columns, flip = analyze(weights, route)
        require(
            (len(span), len(route), len(columns), flip) == (8, length, groups, linear),
            weights,
        )
        samples.append(
            {
                "weights": weights,
                "step": step,
                "vertices": route,
                "scores": [values[v] for v in route],
                "groups": groups,
                "linear": linear,
            }
        )
    return samples


def lists(rank, half_gap):
    if rank == 0:
        if half_gap == 0:
            yield ()
        return
    power = 1 << (rank - 1)
    for b in range(half_gap // power + 1):
        for prefix in lists(rank - 1, half_gap - b * power):
            yield prefix + (power * (1 + 2 * b),)


def deformations():
    rank = 12
    m = 1 << rank
    counts = {}
    for gap in range(0, 19, 2):
        num = 0
        for weights in lists(rank, gap // 2):
            values = scores(weights)
            require(len({v % m for v in values}) == m, weights)
            require(max(values) == m - 1 + gap, weights)
            where = set(values)
            require(all(x in where for x in range(gap, m)), weights)
            require(gap - 1 not in where and m not in where, weights)
            where_by_score = {v: i for i, v in enumerate(values)}
            route = [where_by_score[s] for s in range(gap, m)]
            require(verify_component(weights, 1, route, values) == (0, gap), weights)
            num += 1
        counts[gap] = num
    return {"rank": rank, "lists_by_deficit": counts}


# The first bit of the label on the left is pinned positive. Each
# nonempty choice of negative heavy arms avoiding it is one difference.
def partial(rank, label, *, near_third=False):
    x, y, z = 1, 257, 257**2
    heavy = scores((x + y, x - y, -x + z, -x - z))
    delta = heavy[label]
    left = 1 - ((label >> 1) & 1)
    right = 1 - ((label >> 2).bit_count() & 1)
    first = {(0, 0): "LL", (1, 0): "LLL", (0, 1): "RRR", (1, 1): "LR"}[left, right]
    # To approach one third, shrink a triple only when the 3-digit
    # needs a second block in every step. Paired first blocks use 1.
    full = near_third and left == right
    if near_third and not full:
        first = first[0]
    weights = []
    sides = ""
    for j in range(rank):
        group = first if j == 0 else "LL"
        digit = 3 if j == 0 and not full else 1 << j
        extra = [257 ** (3 + len(weights) + i) for i in range(len(group) - 1)]
        weights.extend(extra + [digit * delta - sum(extra)])
        sides += group
    values = scores(weights)
    where = {v: i for i, v in enumerate(values)}
    require(len(where) == len(values), ("tie", rank, label))
    cells = Counter()
    step_edges = {}
    for actual in range(2, 16, 2):
        for u, value in enumerate(values):
            v = where.get(value + heavy[actual])
            if v is None:
                continue
            require(actual == label, ("other channel", rank, label, actual))
            step_edges[u] = v
            mask = u ^ v
            # Reconstruct the chart independently by propagation along each cycle.
            q = 0
            for side, start, end in (("L", 0, 1), ("R", 2, 3)):
                change = (actual >> start) & 1
                for j, name in enumerate(sides):
                    if side == name and mask >> j & 1:
                        q |= (((u >> j) & 1) ^ change) << j
                        change ^= 1
                require(change != ((actual >> end) & 1), ("cycle product", rank, label))
            cells[mask, q] += 1
    require(len(cells) == (rank if full else 2 * rank - 3), ("lists", rank, label))
    require(all(a.bit_count() >= 2 for a, _ in cells), ("singleton", rank, label))
    if near_third:
        require(
            len(values) - 3 * len(step_edges) == (1 if full else 5),
            ("third", rank, label),
        )
    for (a, b), (c, d) in combinations(cells, 2):
        require(a & c & (b ^ d), ("reading collision", rank, label))
    for (mask, _), count in cells.items():
        require(count << mask.bit_count() == len(values), ("free choices", rank, label))
    route = max(components(step_edges), key=len)
    span, columns, _ = analyze(weights, route)
    require(
        (len(span), len(columns), len(route))
        == (1 << rank, rank, (1 << rank) - (0 if full else 2)),
        (rank, label),
    )
    return {
        "rank": rank,
        "label": label,
        "vertices": len(route),
        "cells": len(cells),
        "readings": len(step_edges),
        "outside": len(values),
    }


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "sharp": sharp(),
                "scan": scan(),
                "deformations": deformations(),
                "near_third": [
                    partial(r, label, near_third=True)
                    for r in range(4, 7)
                    for label in range(2, 16, 2)
                ],
                "partial": [
                    partial(r, label) for r in range(4, 7) for label in range(2, 16, 2)
                ],
            },
            sort_keys=True,
            indent=2,
        )
    )
