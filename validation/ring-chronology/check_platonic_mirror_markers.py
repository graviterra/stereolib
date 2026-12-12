"""Classify ordered triples (fixed marker, first hand, opposite hand) on regular solids.

The distinguished vertices are distinct. Every other vertex carries the same
neutral label. All counts are orbits under proper rotations. Reversing the
orientation fixes every scalar label, and exchanges the two ligand hands.
This is a finite geometric comparison of vertex decorations.
"""

import argparse
import csv
from collections import Counter, deque
from itertools import permutations
from pathlib import Path


def rotation_system(faces):
    """Cyclically order neighbours by tracing the consistently oriented faces."""
    successors = {}
    edges = set()
    for face in faces:
        for i, v in enumerate(face):
            before, after = face[i - 1], face[(i + 1) % len(face)]
            around = successors.setdefault(v, {})
            assert before not in around
            around[before] = after
            edges.add((v, after))
    assert all((v, u) in edges for u, v in edges)
    assert len(successors) - len(edges) // 2 + len(faces) == 2
    order = []
    for v in range(len(successors)):
        around = successors[v]
        walk = [min(around)]
        while around[walk[-1]] not in walk:
            walk.append(around[walk[-1]])
        assert around[walk[-1]] == walk[0] and set(walk) == around.keys()
        order.append(tuple(walk))
    return order


def dual(faces):
    """A dual vertex is a primal face; its neighbours follow its boundary."""
    across = {
        (v, face[(i + 1) % len(face)]): j
        for j, face in enumerate(faces)
        for i, v in enumerate(face)
    }
    return [
        tuple(across[(face[(i + 1) % len(face)], v)] for i, v in enumerate(face))
        for face in faces
    ]


def regular_solids():
    tetra = [(0, 2, 1), (0, 1, 3), (0, 3, 2), (1, 2, 3)]
    octa = []
    for i in range(4):
        j = (i + 1) % 4
        octa.extend([(4, i, j), (5, j, i)])
    icosa = []
    # The two pentagonal belts are joined by ten triangles; cap both ends.
    for i in range(5):
        j = (i + 1) % 5
        icosa.extend([(10, i, j), (j, i, i + 5), (j, i + 5, j + 5), (11, j + 5, i + 5)])
    return {
        "tetrahedron": rotation_system(tetra),
        "cube": dual(octa),
        "octahedron": rotation_system(octa),
        "dodecahedron": dual(icosa),
        "icosahedron": rotation_system(icosa),
    }


def symmetries(stars, orientation):
    """An oriented edge image and one sign determine a whole surface map."""
    result = []
    n = len(stars)
    degree = len(stars[0])
    assert all(len(neighbours) == degree for neighbours in stars)
    v, u = 0, stars[0][0]
    for target in range(n):
        for first in stars[target]:
            image = {v: target, u: first}
            queue = deque([(v, u)])
            visited = set()
            while queue:
                a, anchor = queue.popleft()
                if a in visited:
                    continue
                visited.add(a)
                b = image[a]
                old = stars[a].index(anchor)
                new = stars[b].index(image[anchor])
                for i in range(degree):
                    p = stars[a][(old + i) % degree]
                    q = stars[b][(new + orientation * i) % degree]
                    assert image.setdefault(p, q) == q
                    queue.append((p, a))
            assert len(visited) == n and set(image.values()) == set(range(n))
            result.append(tuple(image[p] for p in range(n)))
    # Exhaustive for the regular solid: an isometry preserves or reverses all
    # oriented face boundaries. Fixing one flagged edge and this sign forces
    # every neighbour image. All directed edge images constructed valid maps.
    assert len(set(result)) == n * degree
    return result


def classify(stars):
    proper, improper = (symmetries(stars, s) for s in (1, -1))
    assert not set(proper).intersection(improper)
    unvisited = set(permutations(range(len(stars)), 3))
    counts = Counter()
    while unvisited:
        marker, first, second = min(unvisited)
        orbit = {(p[marker], p[first], p[second]) for p in proper}
        assert len(orbit) == len(proper) and orbit <= unvisited
        unvisited.difference_update(orbit)
        fixed = [p for p in improper if p[marker] == marker]
        scalar = any(p[first] == first and p[second] == second for p in fixed)
        physical = any(p[first] == second and p[second] == first for p in fixed)
        counts[scalar, physical] += 1

    # Two improper witnesses of the same kind would differ by a proper
    # rotation fixing three vertices. The orbit-size check excludes this.
    # Count eligible triples a second way by the cycle types of the maps.
    scalar_total = physical_total = 0
    for p in improper:
        fixed_points = sum(x == y for x, y in enumerate(p))
        two_cycle_vertices = sum(x != y and p[y] == x for x, y in enumerate(p))
        scalar_total += fixed_points * (fixed_points - 1) * (fixed_points - 2)
        physical_total += fixed_points * two_cycle_vertices
    assert scalar_total == len(proper) * (counts[True, True] + counts[True, False])
    assert physical_total == len(proper) * (counts[True, True] + counts[False, True])
    return (
        len(stars),
        len(proper),
        sum(counts.values()),
        counts[True, True],
        counts[True, False],
        counts[False, True],
        counts[False, False],
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="TSV")
    args = parser.parse_args()
    if not __debug__:
        parser.error("assertions are required")
    rows = [(name, *classify(stars)) for name, stars in regular_solids().items()]
    assert [(row[0], row[4]) for row in rows if row[4]] == [("octahedron", 1)]
    heading = (
        "solid",
        "vertices",
        "proper_rotations",
        "proper_orbits",
        "both_achiral",
        "scalar_only_achiral",
        "physical_only_achiral",
        "neither_achiral",
    )
    if args.export:
        with args.export.open("w", newline="") as stream:
            writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
            writer.writerows([heading, *rows])
    for row in (heading, *rows):
        print(*row, sep="\t")


if __name__ == "__main__":
    main()
