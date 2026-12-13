"""Exact recovery of any dihedrally averaged mirror-balanced tetrachord mixture.

An edge reporter is an E/Z sign equal to a product of two chiral signs.
A four-note reporter uses a product of four. These are imposed relations.
"""

from itertools import combinations

N = 12
FOUR = [
    (0, 1, 4, 6),
    (0, 1, 3, 7),
    (0, 2, 3, 7),
    (0, 2, 4, 8),
    (0, 1, 5, 6),
    (0, 3, 5, 8),
    (0, 1, 2, 5),
]
TWO = [
    (10, 11),
    (0, 8),
    (8, 11),
    (0, 7),
    (4, 7),
    (2, 4),
    (1, 10),
    (5, 8),
    (5, 6),
]


def mask(notes):
    return sum(1 << i for i in notes)


def images(notes):
    return [mask((s * i + j) % N for i in notes) for s in [-1, 1] for j in range(N)]


def rank_mod(rows, p=101):
    pivots = {}
    for row in rows:
        v = row
        for i in range(len(row)):
            if v[i] % p:
                if i not in pivots:
                    pivots[i] = [(a * pow(v[i], -1, p)) % p for a in v]
                    break
                v = [(a - v[i] * b) % p for a, b in zip(v, pivots[i])]
    return len(pivots)


def rank(orbits, reporters):
    signs = [mask(q) for q in reporters]
    tests = [0] + [1 + (1 << j) for j in range(1, 7)] + signs
    tests += [a ^ b for a, b in combinations(signs, 2)]
    matrix = [
        [sum((-1) ** ((x & t).bit_count()) for x in orbit) for orbit in orbits]
        for t in tests
    ]
    return rank_mod(matrix)


def reject_eight(quad_class):
    # Fix a shortest edge by a cyclic rotation. Extend in gap order.
    edges = []
    roots = []
    for gap in range(1, 7):
        roots.append(len(edges))
        edges.extend(mask([j, (j + gap) % N]) for j in range(6 if gap == 6 else 12))
    pair = [[quad_class.get(i ^ j, 0) for j in edges] for i in edges]
    count = 0

    def visit(selected, used, observed):
        nonlocal count
        count += 1
        k = len(selected) + 1
        budget = k * (k - 1) // 2 - 5
        for i in range(selected[-1] + 1, len(edges) - (8 - k)):
            vertices = used | edges[i]
            # 28 possible pairs, at least 23 distinct quartet classes needed.
            # A shared endpoint wastes a pair. Two shared endpoints of a new
            # edge waste two distinct pairs, since all selected edges differ.
            future = max(0, vertices.bit_count() + 2 * (8 - k) - N)
            if (
                observed.bit_count() + k - 1 - (used & edges[i]).bit_count()
                < budget + future
            ):
                continue
            new = observed
            data = pair[i]
            for j in selected:
                new |= data[j]
            if new.bit_count() >= budget + future:
                assert k < 8, "eight reporters cover at least 23 quartet classes"
                visit(selected + (i,), vertices, new)

    for i in roots:
        visit((i,), edges[i], 0)
    return count


def main():
    groups = {}
    for notes in combinations(range(N), 4):
        orbit = images(notes)
        groups[min(orbit)] = orbit
    orbits = list(groups.values())
    quad_class = {x: 1 << i for i, orbit in enumerate(orbits) for x in orbit}
    assert len(groups) == 29
    assert rank(orbits, []) == 6
    assert rank(orbits, FOUR) == rank(orbits, TWO) == 29
    print("29 chord classes, rank 6 without reporters, 29 with 7 quartets or 9 edges")
    print(
        "no eight edges cover 23 quartets, visited partial sets",
        reject_eight(quad_class),
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    main()
