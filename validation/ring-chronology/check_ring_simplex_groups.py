"""Check product simplices by local faces, lattice bases and barycentric grids.

The local check needs no vertex enumeration of the full product polytope.
For every integer target in each factor it either rules out the target,
forces a single site or certifies that the tag must average to 1/2.
"""

import json
import sys
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_simplex_groups import construct


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def blocks():
    """Specify the four projected configurations before the parity change."""
    prism = [(0, 0, 0, 0), (2, 0, 0, 1), (0, 2, 1, 0), (1, 0, 1, 1), (1, 0, -1, 0)]
    prism += [(x, 1, h, 0) for x, h in product(range(2), repeat=2)]
    twenty = [
        (x, x, 2 * i, 2 * j, i) for x, i, j in product((1, 2), range(2), range(2))
    ]
    for x in (1, 2):
        twenty.extend(((x - 1, x + 1, 1, 1, 0), (x + 1, x - 1, 1, 1, 1)))
    twenty.extend(
        (x, 3 - x, z, w, 0)
        for x, z, w in product((1, 2), range(3), range(3))
        if abs(z - w) == 1
    )
    wide = []
    for u, v in ((0, 0), (1, 1), (2, 0)):
        for a, b, c in ((1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)):
            wide.extend((u, v, t * a, t * b, t * c, int(u == 2)) for t in (-1, 1))
    for u, v in ((0, 1), (1, 2), (2, 1)):
        for a, b, c in ((0, 1, 1), (1, 0, 1), (1, 1, 0)):
            wide.extend((u, v, t * a, t * b, t * c, int(t > 0)) for t in (-1, 1))
    shell = [
        v for v in product(range(-1, 2), repeat=3) if min(v) * max(v) >= 0 and any(v)
    ]
    full = []
    for a, b in product(shell, repeat=2):
        if abs(sum(a)) == 2 and abs(sum(b)) != 2:
            tag = int(sum(a) > 0)
            full.extend((a + b + (tag,), b + a + (tag,)))
    return {9: prism, 20: twenty, 42: wide, 96: full}


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def face(rows, q):
    # If a linear form is nonnegative on all remaining differences, then
    # any convex representation uses only the sites where it vanishes.
    active = [
        tuple(x - y for x, y in zip(v[:-1], q, strict=True)) + (v[-1],) for v in rows
    ]
    for j in range(len(q)):
        if all(v[j] >= 0 for v in active) or all(v[j] <= 0 for v in active):
            active = [v for v in active if not v[j]]
    while active:
        old = len(active)
        for c in product((-1, 0, 1), repeat=len(q)):
            values = [dot(c, v[:-1]) for v in active]
            if min(values) >= 0:
                active = [v for v, x in zip(active, values, strict=True) if x == 0]
                if not active:
                    return []
        if old == len(active):
            break
    return active


def local(rows):
    r = len(rows[0]) - 1
    bounds = [
        range(min(col), max(col) + 1)
        for col in zip(*(v[:-1] for v in rows), strict=True)
    ]
    counts = Counter()
    for q in product(*bounds):
        if r > 3 and sum(q) % 2 != int(r >= 5):
            continue
        active = face(rows, q)
        if not active:
            counts["excluded"] += 1
        elif len(active) == 1:
            require(not any(active[0][:-1]), q)
            counts["singletons"] += 1
        else:
            # Taking the same convex combination in this identity gives
            # 4 times the tag average minus two equal to zero.
            require(
                any(
                    all(dot(c, v[:-1]) == 4 * v[-1] - 2 for v in active)
                    for c in product(range(-2, 3), repeat=r)
                ),
                (q, active),
            )
            counts["half_tag"] += 1
    require(counts["singletons"] == len(rows), counts)
    return dict(counts)


def encoded(v):
    coords, tag = v[:-1], v[-1]
    if len(coords) > 3:
        require(sum(coords) % 2 == int(len(coords) >= 5), v)
        coords = (*coords[:-1], sum(coords) // 2)
    return (*coords, tag)


def factors(orders):
    """Align prime-power parts on the right, independently of gcd sorting."""
    parts = defaultdict(list)
    for x in orders:
        p = 2
        while x > 1:
            if p * p > x:
                p = x
            power = 1
            while x % p == 0:
                x //= p
                power *= p
            if power > 1:
                parts[p].append(power)
            p += 1
    result = [1] * max(map(len, parts.values()), default=0)
    for powers in parts.values():
        for i, t in enumerate(sorted(powers, reverse=True), 1):
            result[-i] *= t
    return result


def unimodular(matrix):
    """Integer Euclidean elimination must produce unit pivots at every step."""
    for j in range(len(matrix)):
        row = matrix[j]
        for i in range(j + 1, len(matrix)):
            while matrix[i][j]:
                q = row[j] // matrix[i][j]
                matrix[j], matrix[i] = (
                    matrix[i],
                    [x - q * y for x, y in zip(row, matrix[i], strict=True)],
                )
                row = matrix[j]
        require(abs(row[j]) == 1, (j, row))


def verify(d, orders, sites, grid=False):
    info = construct(d, orders)
    target = factors(orders)
    require(info["dimension"] == d and info["invariant_factors"] == target, info)
    sizes = (
        [9] * info["prisms"]
        + [20] * info["twenties"]
        + [42] * info["forty_twos"]
        + [96] * info["ninety_sixes"]
    )
    bits = info["bits"]
    common = sum(len(next(iter(sites[s]))) - 1 for s in sizes) + bits
    width = common + len(sizes)
    diagonal = [1] * (d - len(target)) + target
    require(
        width <= d
        and diagonal[:common] == [1] * common
        and all(t % 2 for t in diagonal[common:width]),
        info,
    )
    vertices = info["vertices"]
    labels = info["labels"]
    require(len(vertices) == len(labels) == len(set(map(tuple, labels))) == d + 1, info)
    require(vertices[0] == [0] * d, info)
    matrix = []
    for v, label in zip(vertices, labels, strict=True):
        require(
            len(label) == width
            and len(v) == d
            and all(type(x) is int for x in v + label),
            v,
        )
        first = 0
        for j, s in enumerate(sizes):
            end = first + len(next(iter(sites[s]))) - 1
            require((*label[first:end], label[common + j]) in sites[s], label)
            first = end
        require(set(label[first:common]) <= {0, 1}, label)
        require(all(x % t == 0 for x, t in zip(v, diagonal, strict=True)), v)
        reduced = [x // t for x, t in zip(v, diagonal, strict=True)]
        require(
            reduced[:width] == [x - y for x, y in zip(label, labels[0], strict=True)],
            label,
        )
        matrix.append(reduced)
    # The original edge matrix is now a unimodular matrix times the
    # expected Smith diagonal. This also certifies the exact exponent.
    unimodular(matrix[1:])
    count = 0
    if grid:
        exponent = target[-1] if target else 1
        for rows in combinations_with_replacement(vertices, exponent):
            integral = all(sum(col) % exponent == 0 for col in zip(*rows, strict=True))
            require(integral == (rows[0] == rows[-1]), (d, rows))
            count += 1
        require(count == comb(d + exponent, d), count)
    return {
        "dimension": d,
        "blocks": sizes,
        "bits": bits,
        "factors": dict(Counter(target)),
        "barycenters": count,
    }


@cache
def capacities(d):
    # Independent of the optimizer. Even and odd ranks consume one and
    # zero extra coordinates respectively for each nonbinary block.
    return {
        (d - 3 * k - 4 * j - 5 * m - 6 * h - b, d - 4 * k - 5 * j - 6 * m - 7 * h - b)
        for k, j, m, h, b in product(range(d.bit_length() + 1), repeat=5)
        if 9**k * 20**j * 42**m * 96**h * 2**b > d
        and 4 * k + 5 * j + 6 * m + 7 * h + b <= d
    }


def boundaries():
    counts = Counter()
    for d in (*range(1, 11), 16, 17, 18, 19, *range(35, 42), 80, 95, 384):
        ranks = range(d + 2) if d <= 41 else range(d - 11, d + 2)
        for odd, even in product(ranks, repeat=2):
            fits = any(odd <= a and (not even or even <= b) for a, b in capacities(d))
            orders = [2] * even + [3] * odd
            try:
                record = construct(d, orders)
            except ValueError:
                require(not fits, (d, odd, even))
                counts["rejected"] += 1
            else:
                require(fits and len(record["vertices"]) == d + 1, (d, odd, even))
                counts["accepted"] += 1
    for d, orders in (
        (0, ()),
        (-1, ()),
        (True, ()),
        (3, [True]),
        (3, [1]),
        (3, [2.0]),
        (3, [-4]),
    ):
        try:
            construct(d, orders)
        except ValueError:
            continue
        raise AssertionError((d, orders))
    return dict(counts)


def main():
    raw = blocks()
    local_checks = {s: local(rows) for s, rows in raw.items()}
    sites = {s: {encoded(row) for row in rows} for s, rows in raw.items()}
    cases = [
        (1, [], True),
        (3, [4, 9, 5], False),
        (8, [2, 4, 8, 16, 9, 9, 3, 5, 25, 3, 3], False),
        (8, [3, 6, 6, 6, 6], True),
    ]
    cases += [(d, [3] + [6] * (d - 5), True) for d in range(16, 20)]
    cases += [(d, [3] + [6] * (d - 6), False) for d in range(35, 42)]
    cases += [
        (80, [3, 3] + [6] * 72, False),
        (95, [3] + [6] * 88, False),
        (384, [3, 3] + [6] * 374, False),
    ]
    return {
        "local": local_checks,
        "boundaries": boundaries(),
        "examples": [verify(d, orders, sites, grid) for d, orders, grid in cases],
    }


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
