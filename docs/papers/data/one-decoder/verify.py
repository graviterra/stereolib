"""Compute sign lattices directly, using only the standard library and SymPy.

Run with Python 3.10+ and SymPy 1.14.0. No project code or previous report is read.
"""

import json
from collections import Counter
from functools import reduce
from itertools import permutations
from math import factorial
from operator import xor

from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def blocks(r):
    """Parts are labelled by their required incident XOR, on each side."""
    d = (0, 5, 2, 3)[r % 4]
    blocks_lr = [((0,), (0,))]
    if d:
        blocks_lr.extend([((3,), (1, 2)), ((1, 2), (3,))])
    if d == 3:
        blocks_lr.append(((4, 5, 6, 7),) * 2)
    if d == 5:
        blocks_lr.append(((4, 8, 12),) * 2)
    groups = []
    if d == 5:
        groups = [
            (5, 6, 7, 9, 13),
            (10, 16, 17, 18, 25),
            (11, 19, 20, 22, 26),
            (14, 21, 24, 28, 31),
            (15, 23, 27, 29, 30),
        ]

    def rotate(x):
        # Each nibble stands for five bits of even parity.
        result = 0
        for shift in range(0, r - d, 4):
            v = (x >> shift) & 15
            result |= ((2 * v & 15) | (v.bit_count() % 2)) << shift
        return result

    seen = set()
    for x in range(1, 1 << (r - d)):
        if x in seen:
            continue
        orbit = []
        for _ in range(5):
            orbit.append(x)
            seen.add(x)
            x = rotate(x)
        check(x == orbit[0] and len(set(orbit)) == 5, orbit)
        for c in range(1 << d):
            a = 2 * c
            if a >= 1 << d:
                a ^= {2: 7, 3: 11, 5: 37}[d]
            groups.append(
                tuple(
                    (g << d) | q
                    for g, q in zip(orbit, (c, a, a ^ c, c, c), strict=True)
                )
            )
    for g in groups:
        blocks_lr.extend([(g[:2], g[2:]), (g[2:], g[:2])])
    h = 1 << r
    for side in range(2):
        check(sorted(v for b in blocks_lr for v in b[side]) == list(range(h)), r)
    for a, b in blocks_lr:
        check(reduce(xor, a + b) == 0, (a, b))
    # Positions 1 and 2 are the two protected blocks. If d=0 the
    # first two nontrivial blocks are already transposed 2-by-3 blocks.
    check(
        {(len(a) % 2, len(b) % 2) for a, b in blocks_lr[1:3]} == {(1, 0), (0, 1)},
        "parity basis",
    )
    check(len(blocks_lr) == (2 * h - 3) // 5 + 2, "block count")
    return blocks_lr


def template(r):
    fixed, movable = [], []
    for i, (left, right) in enumerate(blocks(r)):
        a, b = left[0], right[0]
        if i == 0:
            movable.append((a, b))
            continue
        # A double star, with the edge labels forced by its leaves.
        fixed.extend((x, b, x) for x in left[1:])
        fixed.extend((a, y, y) for y in right[1:])
        fixed.append((a, b, reduce(xor, right[1:], a)))
        if i >= 3:
            movable.append((left[1], right[1]))
    return fixed, movable


def cycles(p):
    seen = set()
    lengths = []
    for v in range(len(p)):
        if v in seen:
            continue
        n = 0
        while v not in seen:
            seen.add(v)
            v = p[v]
            n += 1
        lengths.append(n)
    return tuple(sorted(lengths))


def partitions(n, lo=1):
    if n == 0:
        yield ()
    for i in range(lo, n + 1):
        for tail in partitions(n - i, i):
            yield (i, *tail)


def representative(sizes):
    p = []
    for k in sizes:
        start = len(p)
        p.extend(range(start + 1, start + k))
        p.append(start)
    return tuple(p)


def binary_rank(matrix):
    basis = {}
    for row in matrix:
        v = sum((x & 1) << i for i, x in enumerate(row))
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return len(basis)


def graph_components(h, edges):
    nbr = [set() for _ in range(2 * h)]
    for a, b, _ in edges:
        nbr[a].add(h + b)
        nbr[h + b].add(a)
    sizes = []
    unseen = set(range(2 * h))
    while unseen:
        stack = [unseen.pop()]
        a = b = 0
        while stack:
            v = stack.pop()
            a += int(v < h)
            b += int(v >= h)
            rest = nbr[v] & unseen
            unseen -= rest
            stack.extend(rest)
        sizes.append((a, b))
    # A forbidden union with total two on a side is one block or two singletons.
    for side in (0, 1):
        seen = set()
        for size in sizes:
            check(min(size) > 0, size)
            if size[side] == 2:
                check(size[1 - side] % 2 == 1, size)
            if size[side] == 1:
                parity = size[1 - side] % 2
                check(parity not in seen, sizes)
                seen.add(parity)
    return sizes


def measure(h, fixed, movable, perm):
    check(sorted(perm) == list(range(len(perm))), perm)
    edges = fixed + [(movable[i][0], movable[j][1], 0) for i, j in enumerate(perm)]
    e = len(edges)
    check(len({(a, b) for a, b, _ in edges}) == e and e % 2 == 1, "simple, odd")
    sizes = graph_components(h, edges)
    # Pinned rows from the two exceptional vertices. Check the syndrome
    # directly on the port signs. It must give all labels, in the same order.
    rows = []
    for side in (0, 1):
        check(
            Counter(edge[side] for edge in edges)
            == Counter(edge[side] for edge in fixed)
            + Counter(edge[side] for edge in movable[: len(perm)]),
            "degrees",
        )
        for i in range(h):
            v = 1 - 2 * side
            row = [1, v]
            syndrome = 0
            for edge in edges:
                p = 1 - 2 * (edge[side] == i)
                if p < 0:
                    syndrome ^= edge[2]
                row.extend((p, v * p))
            check(syndrome == i and row.count(-1) % 2 == 0, "coverage")
            rows.append(row)
    check(reduce(xor, (edge[2] for edge in edges)) == 0, "reversal")
    # The actual lattice generators: a row and all oriented half-differences
    # from that row. Smith factors give the quotient in its own saturation.
    base = rows[0]
    generators = [base] + [
        [(x - y) // 2 for x, y in zip(row, base, strict=True)] for row in rows[1:]
    ]
    rank2 = binary_rank(generators)
    diagonal = smith_normal_form(Matrix(generators), domain=ZZ).diagonal()
    factors = Counter(abs(int(x)) for x in diagonal)
    predicted = (2 * h - 3) // 5 - len(perm) + len(cycles(perm))
    check(len(sizes) == predicted + 2, (sizes, predicted))
    check(factors == {1: 2 * h - predicted, 2: predicted}, (perm, factors))
    check(rank2 == 2 * h - predicted, (perm, rank2))
    return {
        "edges": e,
        "real_rank": len(diagonal),
        "binary_rank": rank2,
        "components": len(sizes),
        "ones": factors[1],
        "twos": factors[2],
        "classes": 1 << factors[2],
    }


def run(r):
    fixed, movable = template(r)
    h = 1 << r
    D = len(movable)
    check(len(fixed) + D == 2 * h - 3, "width")
    # Check the whole family through h=16. At 32 and 64 take one permutation
    # of each cycle type. Equal outcomes within a type are a proof claim.
    perms = (
        permutations(range(D)) if D <= 5 else (representative(p) for p in partitions(D))
    )
    counts = Counter()
    types = set()
    for perm in perms:
        m = measure(h, fixed, movable, perm)
        counts[m["twos"]] += 1
        types.add(cycles(perm))
    check(
        types == set(partitions(D)) and set(counts) == set(range(1, D + 1)), (h, counts)
    )
    # At every smaller allowed odd width test both endpoints, and also
    # one example of every intermediate gap via a single cycle.
    widths = []
    for n in range(2 - D % 2, D, 2):
        values = []
        for k in range(1, n + 1):
            perm = representative((k,) + (1,) * (n - k))
            values.append(measure(h, fixed, movable, perm)["twos"])
        check(values == list(range(D, D - n, -1)), (h, n))
        widths.append({"edges": len(fixed) + n, "gaps": sorted(values)})
    return {
        "h": h,
        "degree_preserving_edges": len(fixed) + D,
        "permutations_available": factorial(D),
        "cycle_types_checked": len(types),
        "full_width_smith_forms": sum(counts.values()),
        "checks_per_gap": dict(counts),
        "gap_one": measure(h, fixed, movable, representative((D,))),
        "largest_gap": measure(h, fixed, movable, tuple(range(D))),
        "smaller_widths": widths,
    }


if __name__ == "__main__":
    results = [run(r) for r in range(2, 7)]
    print(json.dumps(results, indent=2, sort_keys=True))
