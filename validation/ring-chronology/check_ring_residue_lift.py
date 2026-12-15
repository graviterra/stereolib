"""Check residue lifts, midpoint descent, and explicit empty simplices."""

import json
import sys
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_residue_lift import lift


def require(condition, case):
    if not condition:
        raise AssertionError(case)


def determinant(rows):
    if not rows:
        return 1
    return sum(
        (-1) ** i * v * determinant([r[:i] + r[i + 1 :] for r in rows[1:]])
        for i, v in enumerate(rows[0])
        if v
    )


def invariants(points):
    # Direct determinantal divisors, only for small dimensions.
    delta = [[a - b for a, b in zip(x, points[0], strict=True)] for x in points[1:]]
    divisors = [1]
    for k in range(1, len(points[0]) + 1):
        g = gcd(
            *(
                determinant([[row[j] for j in cols] for row in rows])
                for rows in combinations(delta, k)
                for cols in combinations(range(len(points[0])), k)
            )
        )
        if not g:
            break
        divisors.append(g)
    return divisors


def parity(x):
    return sum((v % 2) << i for i, v in enumerate(x))


def binary():
    checked = 0
    for subset in range(1, 256):
        masks = [i for i in range(8) if subset & (1 << i)]
        span = {0}
        for b in masks:
            span |= {x ^ b ^ masks[0] for x in span}
        r = len(span).bit_length() - 1
        for d in range(r, min(3, len(masks) - 1) + 1):
            for orders in product((2, 4, 6, 16), repeat=d - r):
                record = lift(3, masks, orders)
                rows = record["points"]
                require([parity(x) for x in rows] == masks, record)
                require(
                    record["real_affine_rank"] == d
                    and record["binary_affine_rank"] == r,
                    record,
                )
                require(
                    invariants(rows) == [1] * (1 + r) + ([orders[0]] if orders else []),
                    record,
                )
                checked += 1
    # A nontrivial affine change of basis with three independent factors.
    record = lift(6, [24, 3, 12, 22, 23, 13, 2, 25], (2, 4, 12))
    rows = record["points"]
    require([parity(x) for x in rows] == record["masks"], record)
    require(invariants(rows) == [1, 1, 1, 1, 2, 8, 96], record)
    for args in (
        (1, [], ()),
        (2, [0, 4], ()),
        (2, [0, 1, 1], ()),
        (2, [0, 1, 2, 3], [2]),
        (3, [0, 1, 2, 3], [3]),
        (3, [0, 1, 2, 3], [True]),
    ):
        try:
            lift(*args)
        except ValueError:
            continue
        raise AssertionError(args)
    return {"subsets": 255, "small_lifts": checked, "six_coordinates": record}


def representative_checks():
    grid = list(product(range(3), repeat=2))
    sets = transversals = 0
    for subset in range(1, 1 << len(grid)):
        points = [p for i, p in enumerate(grid) if subset & (1 << i)]
        if any(
            ((a[0] + b[0]) // 2, (a[1] + b[1]) // 2) not in points
            for a, b in combinations(points, 2)
            if parity(a) == parity(b)
        ):
            continue
        sets += 1
        whole = invariants(points)
        classes = {}
        for v in points:
            classes.setdefault(parity(v), []).append(v)
        for reps in product(*classes.values()):
            selected = invariants(reps)
            require(
                len(whole) == len(selected)
                and selected[-1] % whole[-1] == 0
                and (selected[-1] // whole[-1]) % 2 == 1,
                (points, reps),
            )
            transversals += 1
    return {"sets": sets, "transversals": transversals}


def caps():
    a = [
        x
        for x in product(range(3), repeat=4)
        if any(x) and (sum(t * t for t in x[:3]) - x[3] ** 2) % 3 == 0
    ]
    seeds = [
        "00001",
        "00011",
        "00101",
        "01122",
        "01221",
        "02122",
        "02211",
        "02212",
        "12122",
    ]
    b = [tuple(map(int, s[i:] + s[:i])) for s in seeds for i in range(5)]
    return a, b


def normal_form(points):
    # Choose an affine basis by ordinary elimination over F_3.
    origin = points[0]
    rows = [[(x - y) % 3 for x, y in zip(q, origin, strict=True)] for q in points]
    r = len(origin)
    for i in range(r):
        j = next(j for j in range(i + 1, len(rows)) if rows[j][i])
        rows[i + 1], rows[j] = rows[j], rows[i + 1]
        pivot = rows[i + 1][:]
        for row in rows:
            t = row[i] * pivot[i] % 3
            for h in range(r):
                row[h] = (row[h] - t * pivot[h]) % 3
            row[i] = t
    return rows


def simplex_checks():
    records = []
    for points, n, first in zip(caps(), (20, 45), (10, 35), strict=True):
        r = len(points[0])
        require(len(set(points)) == len(points) == n, r)
        heads = normal_form(points)
        require(
            heads[: r + 1]
            == [[0] * r] + [[int(i == j) for i in range(r)] for j in range(r)],
            heads,
        )
        for labels in (points, heads):
            for a, b, c in combinations(labels, 3):
                require(any(sum(t) % 3 for t in zip(a, b, c, strict=True)), (a, b, c))
        vertices = [
            h + [3 * int(i == j) for j in range(r + 1, n)] for i, h in enumerate(heads)
        ]
        # Any extra lattice point has an integral numerator with denominator
        # three. Test all such barycenters on the actual integer vertices.
        for i, j, k in combinations_with_replacement(range(n), 3):
            integral = all(
                (a + b + c) % 3 == 0
                for a, b, c in zip(vertices[i], vertices[j], vertices[k], strict=True)
            )
            require(integral == (i == k), (n, i, j, k))
        for d in range(first, n):
            require(d + 1 > comb(2 * (r - 1) - 1, r - 1), d)
            require(all(all(v == 0 for v in row[d:]) for row in vertices[: d + 1]), d)
        records.append(
            {
                "ternary_rank": r,
                "dimension_range": [first, n - 1],
                "barycenters": comb(n + 2, 3),
                "maximal_example": vertices,
            }
        )
    return records


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "binary": binary(),
                "descent": representative_checks(),
                "simplices": simplex_checks(),
            },
            indent=2,
            sort_keys=True,
        )
    )
