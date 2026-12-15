"""Replay the bipartite sign factor, its parity witness and its binary complement.

For an edge ij the two observed signs are z_i + w_j and z_i - w_j.
Their half-sum and half-difference force exactly one endpoint active,
with value ±1. In each component a whole side is active. The prescribed
sums on the two sides must have the parities of their active counts.
Once the active side is forced, a sum h-2 on h signs forces one minus.

Binary masks mark negative signs. The complement is a binary subgroup,
with a separate test for whether it is the full sign set of a real span.
"""

import json
from collections import Counter
from functools import reduce
from itertools import combinations, product
from math import prod
from operator import xor

Row = tuple[int, ...]
Edge = tuple[int, int, int]  # left vertex, right vertex, binary label
Graph = tuple[Edge, ...]
OLD_INDICES = (0, 1, 2, 3, 4, 9, 30, 47, 53, 19, 56, 34)


def require(ok: bool, detail: object) -> None:
    if not ok:
        raise AssertionError(detail)


def double_star(h: int, start: int = 0) -> Graph:
    """On both sides use start as center, followed by the leaves."""
    leaves = range(start + 1, h)
    return (
        *((start, i, i) for i in leaves),
        *((i, start, i) for i in leaves),
        (start, start, 0),
    )


def forest(h: int) -> Graph:
    return ((0, 1, 1), (0, 2, 2), (1, 0, 1), (2, 0, 2), *double_star(h, 3))


def check_base_five() -> int:
    """Verify the five extra groups on five bits and their excluded labels."""
    groups = (
        (5, 6, 7, 9, 13),
        (10, 16, 17, 18, 25),
        (11, 19, 20, 22, 26),
        (14, 21, 24, 28, 31),
        (15, 23, 27, 29, 30),
    )
    covered = sorted(x for g in groups for x in g)
    require(covered == sorted(set(range(4, 32)) - {4, 8, 12}), covered)
    require(all(reduce(xor, g) == 0 for g in groups), groups)
    return len(groups)


def five_sets() -> list[Row]:
    """Lift three cyclic orbits of even five-bit words by maps I,A,A²,I,I."""
    unused = set(range(1, 16))
    cycle = (0, 2, 3, 1)
    groups = []
    while unused:
        g = min(unused)
        word = g | ((g.bit_count() % 2) << 4)
        orbit = []
        for _ in range(5):
            orbit.append(word & 15)
            unused.remove(word & 15)
            word = ((word << 1) & 31) | (word >> 4)
        for c in range(4):
            values = (c, cycle[c], cycle[cycle[c]], c, c)
            group = tuple((x << 2) | y for x, y in zip(orbit, values, strict=True))
            require(reduce(xor, group) == 0, group)
            groups.append(group)
    require(sorted(x for group in groups for x in group) == list(range(4, 64)), groups)
    return groups


def split_forest() -> Graph:
    """Give each vertex outside the first four its index as incident label XOR."""
    edges = list(forest(4))
    for group in five_sets():
        pair, triple = group[:2], group[2:]
        for left, right in ((pair, triple), (triple, pair)):
            edges.extend((i, right[0], i) for i in left[1:])
            edges.extend((left[0], j, j) for j in right[1:])
            edges.append((left[0], right[0], reduce(xor, right[1:], left[0])))
    require(len(edges) == 101, len(edges))
    return tuple(edges)


def component_sizes(h: int, edges: Graph) -> list[tuple[int, int]]:
    neighbors = [set() for _ in range(2 * h)]
    for i, j, _ in edges:
        neighbors[i].add(h + j)
        neighbors[h + j].add(i)
    require(all(neighbors), "isolated vertex")
    unseen = set(range(2 * h))
    sizes = []
    while unseen:
        reached = set()
        todo = [unseen.pop()]
        while todo:
            i = todo.pop()
            reached.add(i)
            new = neighbors[i] & unseen
            todo.extend(new)
            unseen -= new
        left = sum(i < h for i in reached)
        sizes.append((left, len(reached) - left))
    return sorted(sizes)


def check_activity(h: int, sizes: list[tuple[int, int]]) -> None:
    """Track reachable active counts instead of enumerating component choices."""
    counts = {(0, 0)}
    for left, right in sizes:
        counts = {(i + left, j) for i, j in counts} | {
            (i, j + right) for i, j in counts
        }
    for pin in (0, 1):
        admissible = {
            c for c in counts if c[pin] >= h - 2 and not any(n % 2 for n in c)
        }
        require(admissible == {((h, 0), (0, h))[pin]}, (pin, admissible))


def pinned(h: int, edges: Graph, side: int, index: int) -> Row:
    v = 1 - 2 * side
    ports = []
    for edge in edges:
        value = -1 if edge[side] == index else 1
        ports.extend((value, v * value))
    return (1, v, *ports)


def satisfies(row: Row, h: int, edges: Graph) -> bool:
    """Recover twice each vertex coordinate directly from all port pairs."""
    u, v, *ports = row
    z: dict[int, int] = {}
    w: dict[int, int] = {}
    for (i, j, _), a, b in zip(edges, ports[::2], ports[1::2], strict=True):
        if z.setdefault(i, a + b) != a + b or w.setdefault(j, a - b) != a - b:
            return False
    return sum(z.values()) == (h - 2) * (u + v) and sum(w.values()) == (h - 2) * (u - v)


def mask(row: Row) -> int:
    return sum(1 << i for i, x in enumerate(row) if x == -1)


def signs(bits: int, width: int) -> Row:
    return tuple(1 - 2 * ((bits >> i) & 1) for i in range(width))


def binary_rank(words: list[int]) -> int:
    pivots: dict[int, int] = {}
    for word in words:
        while word:
            i = word.bit_length() - 1
            if i not in pivots:
                pivots[i] = word
                break
            word ^= pivots[i]
    return len(pivots)


def rank_lower_bound(rows: list[Row]) -> int:
    """A nonzero minor modulo a prime certifies an equally large real minor."""
    prime = 65537
    pivots: dict[int, list[int]] = {}
    for row in rows:
        x = list(row)
        for i, b in pivots.items():
            if x[i]:
                x = [(t - x[i] * y) % prime for t, y in zip(x, b, strict=True)]
        if any(x):
            j = next(i for i, t in enumerate(x) if t)
            inv = pow(x[j], -1, prime)
            pivots[j] = [(t * inv) % prime for t in x]
    return len(pivots)


def odd_witness(rows: list[Row]) -> Row:
    """Twice the witness is a sum of half-differences, with base L_1."""
    oriented = [tuple(-x for x in r) if i in (2, 3) else r for i, r in enumerate(rows)]
    numerator = [
        sum(base - x for x in col)
        for base, col in zip(rows[1], zip(*oriented, strict=True), strict=True)
    ]
    require(all(t % 4 == 0 for t in numerator), numerator)
    z = tuple(t // 4 for t in numerator)
    require(sum(z) % 2 == 1, z)
    return z


def syndrome(bits: int, edges: Graph) -> int:
    value = 0
    for k, (_, _, label) in enumerate(edges):
        if bits & (1 << (2 * k)):
            value ^= label
    return value


def complement(h: int, edges: Graph, rows: list[Row]) -> dict[str, int]:
    """Check the two transversal lists and the character rank of the kernel."""
    d = 2 * len(edges)
    full = (1 << d) - 1
    require(syndrome(full, edges) == 0, "reversal")
    for side in (0, 1):
        ports = [mask(row[2:]) for row in rows[side * h : (side + 1) * h]]
        require(all(x.bit_count() % 2 == side for x in ports), side)
        require({syndrome(x, edges) for x in ports} == set(range(h)), ports)
    # The dual consists of the syndrome bits and the all-ones parity check.
    dual = set()
    for value in range(h):
        word = sum(
            1 << (2 * k)
            for k, (_, _, a) in enumerate(edges)
            if (a & value).bit_count() % 2
        )
        dual.update((word, word ^ full))
    require(len(dual) == 2 * h, "dependent checks")
    dimension = d - h.bit_length()
    # Equal coordinate characters differ by a dual word. Distinct characters
    # are orthogonal on the kernel, so the number of classes is the real rank.
    rank = len({min((1 << j) ^ w for w in dual) for j in range(d)})
    require(rank > dimension, (rank, dimension))
    return {"binary_dimension": dimension, "real_rank": rank}


def absolute_dots(rows: list[Row]) -> dict[int, int]:
    return dict(
        Counter(
            abs(sum(x * y for x, y in zip(a, b, strict=True)))
            for a, b in combinations(rows, 2)
        )
    )


def five_edges(edges: Graph, rows: list[Row]) -> dict:
    """Exhaust the 12-arm cube and both 10-port tilings, including reversals."""
    expected = set(rows) | {tuple(-x for x in r) for r in rows}
    actual = {r for r in product((-1, 1), repeat=12) if satisfies(r, 4, edges)}
    require(actual == expected and len(actual) == 16, "sign cube")
    kernel = [
        x for x in range(1024) if x.bit_count() % 2 == 0 and not syndrome(x, edges)
    ]
    require(len(kernel) == 128 and binary_rank(kernel) == 7, "kernel size")
    kernel_rows = [signs(x, 10) for x in kernel]
    distinct_columns = len(set(zip(*kernel_rows, strict=True)))
    require(rank_lower_bound(kernel_rows) == distinct_columns == 8, "kernel rank")
    for side in (0, 1):
        counts = Counter(
            mask(r[2:]) ^ x
            for r in actual
            if r[0] * r[1] == (-1) ** side
            for x in kernel
        )
        require(
            counts == {x: 2 for x in range(1024) if x.bit_count() % 2 == side}, side
        )
    z = odd_witness(rows)
    require(sum(z) == 17, z)
    # The earlier example in direct-product.tex uses six bits, parity and zero.
    old = [tuple(1 - 2 * ((a >> j) & 1) for a in OLD_INDICES) for j in range(6)]
    old.extend((tuple((-1) ** a.bit_count() for a in OLD_INDICES), (1,) * 12))
    new_dots, old_dots = absolute_dots(rows), absolute_dots(old)
    require(new_dots == {0: 22, 4: 6} and old_dots == {0: 18, 4: 10}, "dot counts")
    return {
        "signs_in_span": len(actual),
        "witness": z,
        "witness_sum": sum(z),
        "old_absolute_dots": old_dots,
        "new_absolute_dots": new_dots,
        "kernel_signs": len(kernel),
        "kernel_span_signs": 1 << distinct_columns,
        "words_per_reading": len(counts),
        "joint_lifts_per_word": 2,
    }


def check_case(h: int, edges: Graph) -> dict:
    sizes = component_sizes(h, edges)
    require(len(sizes) in (1, 3, 27) and len(edges) % 2 == 1, sizes)
    check_activity(h, sizes)
    rows = [pinned(h, edges, side, i) for side in (0, 1) for i in range(h)]
    require(all(satisfies(r, h, edges) and prod(r) == 1 for r in rows), h)
    real = rank_lower_bound(rows)
    require(real == 2 * h, real)
    binary = binary_rank(
        [mask(r) ^ mask(rows[0]) for r in rows] + [(1 << len(rows[0])) - 1]
    )
    require(real - binary == (25 if h == 64 else 1), binary)
    result = {
        "h": h,
        "edges": len(edges),
        "components": sizes,
        "real_rank": real,
        "binary_rank": binary,
        "rank_gap": real - binary,
        "witness_sum": sum(odd_witness(rows)),
        "complement": complement(h, edges, rows),
    }
    if len(edges) == 5:
        result["exhaustive"] = five_edges(edges, rows)
    return result


if __name__ == "__main__":
    cases = [
        check_case(h, make(h)) for h in (4, 8, 16, 32) for make in (forest, double_star)
    ]
    cases.append(check_case(64, split_forest()))
    print(
        json.dumps(
            {"cases": cases, "base_five_groups": check_base_five()},
            indent=2,
            sort_keys=True,
        )
    )
