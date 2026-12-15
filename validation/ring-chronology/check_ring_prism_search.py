"""Check a prism_nines CSV and the two sharpness examples in the nine-point note.

The report is a consistency check. Recompute its rows with prism_nines.c for
the full exclusion. The examples below are verified without using that search.
"""

import csv
import json
import sys
from collections import Counter
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path

from check_ring_prism_nines import frames

# Four unit columns followed by these six barycentric columns, written as rows.
EXAMPLES = {
    19: (
        (
            (17, 11, 7, 4),
            (7, 4, 17, 11),
            (15, 2, 4, 18),
            (10, 12, 10, 7),
            (6, 8, 13, 12),
            (4, 18, 16, 1),
        ),
        (1, 3, 11, 1, 1, 0, 0, 2, 0, 0),
    ),
    31: (
        (
            (29, 21, 8, 5),
            (15, 4, 26, 18),
            (18, 13, 30, 2),
            (13, 18, 2, 30),
            (15, 17, 13, 18),
            (18, 14, 30, 1),
        ),
        (3, 2, 2, 21, 1, 2, 0, 0, 0, 0),
    ),
}


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def determinant(rows):
    if not rows:
        return 1
    return sum(
        (-1) ** j * a * determinant(tuple(row[:j] + row[j + 1 :] for row in rows[1:]))
        for j, a in enumerate(rows[0])
        if a
    )


def check_example(p, data):
    extra, counts = data
    unit = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))
    sites = unit + extra
    require(len(set(sites)) == 10 and all(sum(v) % p == 1 for v in sites), p)
    require(sum(counts) == p and min(counts) >= 0 and counts.count(0) == 4, p)
    total = [
        sum(t * x for t, x in zip(counts, row, strict=True))
        for row in zip(*sites, strict=True)
    ]
    require(all(x % p == 0 for x in total), total)
    # Signed maximal minors span the relation space if any is nonzero.
    # Checking every multiple on all fives includes all smaller supports.
    checked = 0
    for group in combinations(sites, 5):
        coeffs = [
            (-1) ** j * determinant(group[:j] + group[j + 1 :]) % p for j in range(5)
        ]
        require(any(coeffs), group)
        for t in range(1, p):
            require(sum(t * a % p for a in coeffs) != p, (group, coeffs, t))
            checked += 1
    return {
        "sites": sites,
        "counts": counts,
        "total": total,
        "multiples_checked": checked,
    }


def check_table(file):
    with Path(file).open(newline="") as source:
        table = [list(map(int, row)) for row in csv.reader(source)]
    primes = [p for p in range(3, 420) if all(p % t for t in range(2, isqrt(p) + 1))]
    require(
        [row[0] for row in table] == primes,
        "expected each odd prime through 419 in order",
    )
    for row in table:
        require(len(row) == 15 and min(row) >= 0, row)
        p = row[0]
        require(row[6] == sum(row[7:14]) and row[6] > 0, row)
        require(not any(row[10:14]), row)
        require(bool(row[14]) == (p in EXAMPLES), row)
        n = (p - 1) // 2
        classes = ((n + 1) * (n + 2) + 4 * (n % 3 == 0)) // 6
        require(row[7] + row[8] >= classes and row[8] > 0, row)
    return {
        "prime_count": len(table),
        "nine_leaves": sum(r[6] for r in table),
        "prism_leaves": sum(r[7] + r[8] for r in table),
        "minimum_six_leaves": sum(r[9] for r in table),
        "primes_with_minimum_six": [r[0] for r in table if r[9]],
        "ten_leaves": {r[0]: r[14] for r in table if r[14]},
    }


def ten_orbits(path, p, expected):
    """Minimize the sorted residual six columns over all ordered affine frames."""
    units = tuple(tuple(int(i == j) for i in range(3)) for j in range(4))
    sites = range(10)
    bases = [(b, [j for j in sites if j not in b]) for b in combinations(sites, 4)]
    points = list(product(range(p), repeat=3))
    orders = [
        [(x * p + y) * p + z for x, y, z, _ in permutations((*v, (1 - sum(v)) % p))]
        for v in points
    ]
    classes = {}
    with Path(path).open(newline="") as source:
        rows = list(csv.reader(source))
    require(len(rows) == expected, (p, len(rows)))
    for row in rows:
        prime, *v = map(int, row)
        require(prime == p and len(v) == 24 and all(0 <= x < p for x in v), row)
        extra = tuple(tuple(v[j : j + 4]) for j in range(0, 24, 4))
        require(all(sum(q) % p == 1 for q in extra), row)
        data = units + tuple(q[:3] for q in extra)
        require(len(set(data)) == 10, row)
        forms = Counter(
            tuple(sorted(values))
            for rest in frames(p, data, sites, bases)
            for values in zip(*(orders[x] for x in rest), strict=True)
        )
        best = min(forms)
        # The frames reaching a given normal form constitute a torsor
        # for the affine stabilizer of the set.
        require(classes.setdefault(best, forms[best]) == forms[best], row)
    histogram = dict(Counter(classes.values()))
    require(histogram == ({1: 4, 2: 15, 4: 8} if p == 19 else {4: 1}), histogram)
    return {
        "classes": len(classes),
        "stabilizers": histogram,
        "canonical_extra_points": [[points[i] for i in key] for key in sorted(classes)],
    }


if __name__ == "__main__":
    if len(sys.argv) not in (2, 4):
        raise SystemExit("usage: check_ring_prism_search.py search.csv [ten19 ten31]")
    table = check_table(sys.argv[1])
    orbits = {
        p: ten_orbits(path, p, table["ten_leaves"][p])
        for p, path in zip((19, 31), sys.argv[2:])
    }
    print(
        json.dumps(
            {
                "report": table,
                "ten_orbits": orbits,
                "examples": {p: check_example(p, data) for p, data in EXAMPLES.items()},
            },
            sort_keys=True,
            indent=2,
        )
    )
