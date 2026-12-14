"""Independent finite checks for the binary carry theorem and partial ring covers.

Uses exact integer scores. The order test covers normalized permutations on
three binary coordinates, with one variable for each active linear form.
The ring examples separately test ordinary scores, heavy signs and readings.
"""

import json
from collections import Counter, defaultdict
from itertools import combinations, permutations


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def scores(weights):
    result = [0]
    for w in weights:
        result += [s + w for s in result]
    return result


def paths(values, step):
    """Directed paths for all pairs at difference step. Reject ties touching edges."""
    where = defaultdict(list)
    for u, s in enumerate(values):
        where[s].append(u)
    nxt = {}
    for s, us in where.items():
        vs = where.get(s + step)
        if vs:
            if len(us) != 1 or len(vs) != 1:
                return None
            nxt[us[0]] = vs[0]
    lengths = Counter()
    for u in set(range(len(values))).difference(nxt.values()):
        n = 1
        while u in nxt:
            n += 1
            u = nxt[u]
        lengths[n] += 1
    require(sum(n * c for n, c in lengths.items()) == len(values), "lost vertex")
    return nxt, lengths


def check_counter(weights, values, step, blocks, edges, lengths):
    """Compare *all* actual directed edges with the supposed block carries."""
    expected = {}
    for k, block in enumerate(blocks):
        require(
            sum(w for i, w in enumerate(weights) if block >> i & 1) == step << k,
            ("block sum", weights, blocks),
        )
        lower = sum(blocks[:k])
        for u in range(len(values)):
            if u & (lower | block) == lower:
                require(u not in expected, "ambiguous carry")
                expected[u] = u ^ (lower | block)
        actual = sum(n * count for n, count in lengths.items() if n >= 2 ** (k + 1))
        expected_count = len(values) >> ((lower | block).bit_count() - k - 1)
        require(actual == expected_count, ("tail", k, actual, expected_count))
    require(expected == edges, ("unexpected directed step", weights, step, blocks))


def check_orders():
    """All possible normalized score tables on F_2^3, with the origin fixed."""
    counts = Counter()
    for order in permutations(range(1, 8)):
        table = (0,) + order
        forms = {}
        for bit in range(1, 8):
            # Minus the unnormalized Walsh coefficient is 4 times the weight.
            value = sum(
                v if (bit & i).bit_count() % 2 else -v for i, v in enumerate(table)
            )
            if value:
                forms[bit] = value
        weights = list(forms.values())
        values = scores(weights)
        embedded = [
            sum(((bit & i).bit_count() % 2) << j for j, bit in enumerate(forms))
            for i in range(8)
        ]
        require([values[u] for u in embedded] == [4 * v for v in table], "inversion")
        counts["orders"] += 1
        multiplicity = Counter(values)
        if not all(multiplicity[4 * i] == 1 for i in range(8)):
            counts["tie_on_progression"] += 1
            continue
        result = paths(values, 4)
        if result is None:
            counts["tie_on_another_edge"] += 1
            continue
        counts["unique_on_all_edges"] += 1
        require(sorted(weights) == [4, 8, 16], ("unexpected survivor", table, weights))
        blocks = [1 << weights.index(4 << i) for i in range(3)]
        check_counter(weights, values, 4, blocks, *result)
    require(
        counts
        == {
            "orders": 5040,
            "tie_on_progression": 4704,
            "tie_on_another_edge": 168,
            "unique_on_all_edges": 168,
        },
        counts,
    )
    return counts


def partial(weights, x, y, z, expected_cells, expected_readings):
    """All ordinary groups on L. Enumerate pinned heavy signs and exact prefix cells."""
    values = scores(weights)
    where = {s: u for u, s in enumerate(values)}
    require(len(where) == len(values), "ordinary tie")
    heavy = (x + y, x - y, -x + z, -x - z)
    cells = Counter()
    for label, target in enumerate(scores(heavy)):
        if not label or label & 1:
            continue  # empty is the inside solution, first heavy sign is pinned positive
        for u, value in enumerate(values):
            v = where.get(value + target)
            if v is None:
                continue
            mask = u ^ v
            require(
                mask
                and mask.bit_count() % 2 == 1 - ((label >> 1) & 1)
                and (label >> 2) in (1, 2),
                ("wrong cycle product", mask, label),
            )
            # A negative actual coefficient is corrected by the preceding split parity.
            q = 0
            earlier = 0
            for i in range(len(weights)):
                if mask >> i & 1:
                    q |= (((u >> i) & 1) ^ earlier) << i
                    earlier ^= 1
            cells[label, mask, q] += 1
    occupied = set()
    for (_, mask, q), count in cells.items():
        points = {u for u in range(len(values)) if u & mask == q}
        require(
            count == len(points) and occupied.isdisjoint(points), "reading collision"
        )
        occupied.update(points)
    require(
        len(cells) == expected_cells and len(occupied) == expected_readings,
        ("partial cover", len(cells), len(occupied)),
    )
    return {
        "cells": len(cells),
        "outside_readings": len(occupied),
        "available": len(values),
    }


def check_segments():
    """Test the local equivalence and each possible nested stretch separately."""
    counts = Counter()
    for size in range(1, 6):
        for weights in combinations(range(1, 11), size):
            values = scores(weights)
            bounded = max(Counter(values).values()) <= 2
            for step in range(1, sum(weights) + 1):
                result = paths(values, step)
                if result is None or not result[0]:
                    continue
                edges, _ = result
                for u in edges.keys() - set(edges.values()):
                    masks = []
                    while u in edges:
                        masks.append(u ^ edges[u])
                        u = edges[u]
                    counts["components"] += 1
                    span = {0}
                    for mask in masks:
                        span |= {v ^ mask for v in span}
                    full = len(span) == len(masks) + 1
                    chain = all(a & b in (a, b) for a in masks for b in masks)
                    counts["full"] += int(full)
                    counts["multiplicity_above_two"] += int(not bounded)
                    require(full == chain, (weights, step, masks))
                    for left in range(len(masks)):
                        used = set()
                        for right in range(left, len(masks)):
                            mask = masks[right]
                            if any(mask & b not in (mask, b) for b in used):
                                break
                            used.add(mask)
                            k = (1 << len(used)) - 1
                            counts["nested_stretches"] += 1
                            counts["strict_extensions"] += int(right - left + 1 < k)
                            require(
                                any(
                                    set(masks[a : a + k]) == used
                                    for a in range(
                                        max(0, right - k + 1),
                                        min(left, len(masks) - k) + 1,
                                    )
                                ),
                                ("cannot extend", weights, step, masks, left, right),
                            )
    return counts


def grid():
    i, a, b, c, j, e, f, g, x = (257**k for k in range(9))
    y, z = i + a + b, j + e + f
    d, h = -y - i - c, -z - j - g
    weights = [i, e, a, c, f, g, h, j, b, d]
    require({y, z, -y, -z} <= set(scores(weights)), "missing cycle")
    return partial(weights, x, y, z, 8, 128)


def model(rank):
    y, z, x = 1, 257, 257**2
    weights = []
    blocks = []
    for k in range(rank):
        first = len(weights)
        independent = [257 ** (3 + first + i) for i in range(2 if k == 0 else 1)]
        weights.extend(independent + [(y << k) - sum(independent)])
        blocks.append((1 << len(weights)) - (1 << first))
    weights.append(z)
    values = scores(weights)
    result = paths(values, y)
    require(result is not None, "unexpected tie")
    edges, lengths = result
    check_counter(weights, values, y, blocks, edges, lengths)
    require(max(lengths) == 1 << rank, "missing full path")
    expected = sum(len(values) >> (3 + 2 * k) for k in range(rank))
    report = partial(weights, x, y, z, 2 * rank, expected)
    return dict(
        report, rank=rank, paths_by_vertex_count=dict(lengths), edges=len(edges)
    )


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "normalized_orders": check_orders(),
                "local_paths": check_segments(),
                "four_cycle": grid(),
                "partial_counters": [model(r) for r in range(1, 7)],
            },
            indent=2,
            sort_keys=True,
        )
    )
