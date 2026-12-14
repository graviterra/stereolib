"""Exact finite reduction for four singleton weights of type (w,w,w,v).

The fourth group is empty in the three-group search. A word is the mask
of negative selected readings. An edge is a pair of groups supporting 2w.
We enumerate partitions of the word cube into at most six rectangles,
then test necessary linear relations with integer elimination.
"""

import json
from itertools import permutations, product
from math import gcd

EDGES = (3, 5, 6, 9, 10, 12)
EXPECTED = (3, 5, 10, 3, 5, 12, 12, 10, 10, 12, 12, 5, 3, 10, 5, 3)


def nonempty_families(mask):
    words = [x for x in range(mask + 1) if x & mask == x]
    for subset in range(1, 1 << len(words)):
        yield tuple(x for i, x in enumerate(words) if subset >> i & 1)


def covers(n):
    full = (1 << n) - 1
    choices = [[] for _ in range(1 << n)]
    by_mask = {}
    for edge in EDGES:
        for left in nonempty_families(edge & full):
            if len({x.bit_count() % 2 for x in left}) != 1:
                continue
            for right in nonempty_families(full & ~edge):
                rectangle = (edge, left, right)
                words = [x | y for x, y in product(left, right)]
                mask = sum(1 << x for x in words)
                by_mask[edge, mask] = rectangle
                for x in words:
                    choices[x].append((mask, rectangle))

    def fill(rest, unused, rectangles):
        if not rest:
            yield rectangles
        elif len(unused) == 1:
            last = by_mask.get((next(iter(unused)), rest))
            if last:
                yield rectangles + [last]
        else:
            word = (rest & -rest).bit_length() - 1
            for mask, rectangle in choices[word]:
                edge = rectangle[0]
                if edge in unused and mask & rest == mask:
                    yield from fill(
                        rest ^ mask, unused - {edge}, rectangles + [rectangle]
                    )

    yield from fill((1 << (1 << n)) - 1, set(EDGES), [])


def span(generators):
    space = {0}
    for x in generators:
        if x not in space:
            space |= {x ^ y for y in space}
    return space


def profiles(n):
    # Translations may negate the exceptional weight v. Both signs of v
    # are allowed in the subsequent exact linear test.
    maps = []
    for perm in permutations(range(n)):
        images = (*perm, 3) if n == 3 else perm
        maps.append(
            tuple(
                sum(1 << images[i] for i in range(4) if x >> i & 1) for x in range(16)
            )
        )
    seen = set()
    words = range(1 << n)
    for rectangles in covers(n):
        edges = [0] * len(words)
        for edge, left, right in rectangles:
            for x, y in product(left, right):
                edges[x | y] = edge
        if tuple(edges) in seen:
            continue
        for mapping in maps:
            for shift in words:
                # Apply the same permutation to words and to edge vertices.
                image = [0] * len(words)
                for x in words:
                    image[mapping[x] ^ shift] = mapping[edges[x]]
                seen.add(tuple(image))
        kernels = []
        for i in range(n):
            kernels.append(
                span(
                    a ^ b
                    for edge, left, right in rectangles
                    for side in (right if edge >> i & 1 else left,)
                    for a, b in product(side, repeat=2)
                )
            )
        yield tuple(edges), kernels


def graph(edges, kernels):
    def state(i, r):
        if i == len(kernels):
            return (-1, 0)
        return i, min(r ^ d for d in kernels[i])

    equations = set()
    for r, edge in enumerate(edges):
        for pair, label in ((edge, 0), (15 ^ edge, 1 + r.bit_count() % 2)):
            x, y = (state(i, r) for i in range(4) if pair >> i & 1)
            equations.add((x, y, label))
    vertices = sorted({x for a, b, _ in equations for x in (a, b)})
    return vertices, [
        (vertices.index(a), vertices.index(b), c) for a, b, c in sorted(equations)
    ]


def row(size, *terms):
    result = [0] * size
    for i, value in terms:
        result[i] += value
    return tuple(result)


def reduce_by(vector, col, pivot):
    if not vector[col]:
        return vector
    x, y = vector[col], pivot[col]
    res = tuple(y * a - x * b for a, b in zip(vector, pivot, strict=True))
    factor = gcd(*res)
    return res if factor <= 1 else tuple(a // factor for a in res)


def forced_zero(vector, pivots):
    for col, pivot in pivots:
        vector = reduce_by(vector, col, pivot)
    return not any(vector)


def coefficient_choices(variables, edges, equations):
    size = len(variables) + 2
    excluded = [row(size, (-2, 1)), row(size, (-1, 1))]
    excluded.extend(row(size, (-2, a), (-1, 1)) for a in (-3, -1, 1, 3))
    initial = []
    for i, (g, r) in enumerate(variables):
        unit = row(size, (i, 1))
        if g < 0:
            initial.append((i, unit))
            continue
        excluded.append(unit)
        for j, (h, s) in enumerate(variables[:i]):
            if h < 0:
                continue
            different_bit = g == h and ((r ^ s) >> g) & 1
            cancel = g != h and ((1 << g) | (1 << h)) in edges
            if different_bit or cancel:
                excluded.extend(row(size, (i, 1), (j, sign)) for sign in (-1, 1))

    # Every variable is a signed representative of a magnitude. Its first
    # incidence can have coefficient +1 by changing this representative.
    degree = [sum(i in (a, b) for a, b, _ in equations) for i in range(len(variables))]
    used = set()
    menus = []
    pending = list(equations)

    def priority(item):
        a, b, _ = item
        return int(a in used) + int(b in used), degree[a] + degree[b]

    while pending:
        a, b, label = max(pending, key=priority)
        pending.remove((a, b, label))
        u, v = ((2, 0), (1, 1), (1, -1))[label]
        menus.append(
            [
                row(size, (a, x), (b, y), (-2, u), (-1, v))
                for x in ((1, -1) if a in used else (1,))
                for y in ((1, -1) if b in used else (1,))
            ]
        )
        used.update((a, b))

    def visit(step, pivots, nonzero):
        if step == len(menus):
            yield pivots
            return
        for candidate in menus[step]:
            for col, pivot in pivots:
                candidate = reduce_by(candidate, col, pivot)
            if not any(candidate):
                yield from visit(step + 1, pivots, nonzero)
                continue
            col = next(i for i, x in enumerate(candidate) if x)
            new = []
            for test in nonzero:
                reduced = reduce_by(test, col, candidate)
                if not any(reduced):
                    break
                new.append(reduced)
            else:
                yield from visit(step + 1, pivots + [(col, candidate)], new)

    yield from visit(0, initial, excluded)


def valid_triples(variables, pivots):
    # Independently choose a signing from each of three disjoint groups.
    # A forced singleton target must have the right product and can be
    # attained in only one orientation for a fixed choice of the states.
    by_group = [[i for i, (g, _) in enumerate(variables) if g == j] for j in range(3)]
    for indices in product(*by_group):
        r = sum(variables[i][1] & (1 << g) for g, i in enumerate(indices))
        rho = (-1) ** r.bit_count()
        seen = set()
        for signs in product((-1, 1), repeat=3):
            for a, b in ((1, 1), (1, -1), (3, 1), (3, -1)):
                test = row(
                    len(variables) + 2,
                    *zip(indices, signs, strict=True),
                    (-2, a),
                    (-1, b),
                )
                if forced_zero(test, pivots):
                    if rho != (-b if a == 1 else b) or (a, b) in seen:
                        return False
                    seen.add((a, b))
    return True


def check(n):
    count = feasible = 0
    survivors = []
    for edges, kernels in profiles(n):
        count += 1
        variables, equations = graph(edges, kernels)
        for i, pivots in enumerate(coefficient_choices(variables, edges, equations)):
            feasible += int(i == 0)
            if n == 4 or valid_triples(variables, pivots):
                survivors.append(edges)
                break
    if survivors != [EXPECTED[: 1 << n]]:
        raise AssertionError(f"Recheck matching profiles with {n} groups: {survivors}")
    return {"profiles": count, "after_equations": feasible, "survivors": survivors}


if __name__ == "__main__":
    print(json.dumps({"three": check(3), "four": check(4)}, indent=2))
