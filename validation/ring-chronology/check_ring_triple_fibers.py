"""Check the complete three-triple score profiles and ambiguity masks.

Run from the validation directory or the repo root. Override the old
multiplicity-one restriction by allowing every distinct hidden score.
The geometric proof in the manuscript is independent of this test.
"""

import json
from collections import Counter
from itertools import combinations, product
from math import prod

import check_ring_unique_triples as symbolic


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def shapes():
    totals = Counter()
    surviving = []
    for name, weights in symbolic.CHAMBERS.items():
        full, _ = symbolic.spectrum(weights)
        scores = list(dict.fromkeys(full))
        for axes in symbolic.profiles(len(scores)):
            totals["profiles"] += 1
            entry = scores[axes[0][0]]
            total = symbolic.add(*(scores[i] for axis in axes for i in axis))
            start = symbolic.Space().impose(
                symbolic.add(total, symbolic.scale(-8, entry))
            )
            if start is None:
                continue
            totals["centered"] += 1
            visible = symbolic.blocks(axes, scores)
            spaces = symbolic.fit_accepted(start, visible, scores)
            totals["accepting_profiles"] += bool(spaces)
            for space in spaces:
                if symbolic.forced_collision(space, visible, full):
                    continue
                # These are candidate subspaces, not an assertion that every
                # parameter in a surviving region gives an exact system.
                require(
                    name == "u<v<w, w=u+v" and space == symbolic.Space(),
                    (name, axes, space),
                )
                surviving.append(axes)
    expected = {
        ((0, 0, 0, 1), (0, 0, 0, 2), (0, 3, 3, 3)),
        ((0, 0, 0, 3), (0, 1, 1, 1), (0, 2, 2, 2)),
    }
    require(set(surviving) == expected and len(surviving) == 2, surviving)
    return {"counts": dict(totals), "surviving_candidates": surviving}


def cube(k):
    return product((1, -1), repeat=k)


def masks():
    tetrahedron = [x for x in cube(3) if prod(x) == 1]
    states = list(product(tetrahedron, repeat=3))
    families = {}
    for center in states:
        ambiguous = set()
        for ix, visible in enumerate(states):
            scores = [
                sum(a * b for a, b in zip(x, c, strict=True))
                for x, c in zip(visible, center, strict=True)
            ]
            witnesses = [
                u
                for u in cube(3)
                if len({s - 2 * h for s, h in zip(scores, u, strict=True)}) == 1
            ]
            distance = sum(x != c for x, c in zip(visible, center, strict=True))
            require(len(witnesses) == 1 + int(distance in (0, 3)), (ix, center))
            if len(witnesses) == 2:
                require(all(len(set(u)) == 1 for u in witnesses), witnesses)
                ambiguous.add(ix)
        require(len(ambiguous) == 28, center)
        families[center] = frozenset(ambiguous)
    require(len(set(families.values())) == 64, families)
    intersections = Counter()
    for a, b in combinations(states, 2):
        d = sum(x != y for x, y in zip(a, b, strict=True))
        overlap = len(families[a] & families[b])
        require(overlap == 3 ** (3 - d) * 2**d + 2 * (d == 3), (a, b, overlap))
        intersections[overlap] += 1
    return {
        "distinct_masks": len(set(families.values())),
        "unordered_intersections": dict(intersections),
    }


def designs():
    results = {}
    for k in range(3, 7):
        centers = list(product(range(4), repeat=k))
        if k % 2:
            centers = [c for c in centers if sum(c) % 4 == 0]
        # Fast multiplication by the ambiguity matrix I + (J-I) tensor k.
        size = 4**k
        vector = [0] * size
        for c in centers:
            vector[sum(x * 4**i for i, x in enumerate(c))] = 1
        y = vector.copy()
        for i in range(k):
            step = 4**i
            for j in range(size):
                if (j // step) % 4 == 0:
                    indices = [j + r * step for r in range(4)]
                    total = sum(y[r] for r in indices)
                    for r in indices:
                        y[r] = total - y[r]
        loads = {x + z for x, z in zip(vector, y, strict=True)}
        require(
            len(loads) == 1 and next(iter(loads)) * size == len(centers) * (1 + 3**k), k
        )
        # Direct elimination on the small matrix, over an odd prime.
        if k == 3:
            words = list(product(range(4), repeat=k))
            rows = [
                [
                    1 + int(c == w or all(x != z for x, z in zip(c, w, strict=True)))
                    for w in words
                ]
                for c in words
            ]
            pivots = {}
            for row in rows:
                for i in range(size):
                    if not row[i]:
                        continue
                    if i not in pivots:
                        pivots[i] = [(x * pow(row[i], -1, 101)) % 101 for x in row]
                        break
                    row = [
                        (x - row[i] * z) % 101
                        for x, z in zip(row, pivots[i], strict=True)
                    ]
            require(len(pivots) == 37, len(pivots))
        results[k] = {
            "centers": len(centers),
            "ambiguous_appearances": next(iter(loads)),
            "joint_count_per_word": len(centers) + next(iter(loads)),
        }
    return results


if __name__ == "__main__":
    print(
        json.dumps(
            {"scores": shapes(), "geometry": masks(), "designs": designs()},
            indent=2,
            sort_keys=True,
        )
    )
