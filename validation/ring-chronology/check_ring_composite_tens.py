"""Exclude lifts of the two exceptional ten-site families to composite orders.

Read the canonical extra columns from check_ring_prism_search.py.  For each
representative, exhibit a six-subset with no lift passing the five-site test
at p*q.  The prime enumeration is a prerequisite, not repeated here.
"""

import json
import sys
from functools import cache
from itertools import permutations, product
from math import gcd
from pathlib import Path

from check_ring_prism_search import determinant, require

# Two extra columns, relative to an ordered affine basis of four sites.
PATTERNS = {
    19: (
        ((2, 3, 5, 10), (3, 2, 10, 5)),
        ((2, 9, 13, 15), (3, 13, 12, 11)),
        ((2, 9, 13, 15), (5, 2, 10, 3)),
        ((2, 3, 5, 10), (17, 7, 4, 11)),
    ),
    31: (((4, 15, 18, 26), (21, 29, 5, 8)),),
}
BASIS = tuple(tuple(int(i == j) for i in range(4)) for j in range(4))


def locate(p, extra):
    sites = BASIS + tuple((*v, (1 - sum(v)) % p) for v in extra)
    lookup = {x: i for i, x in enumerate(sites)}
    require(len(lookup) == len(sites) == 10, sites)
    for indices in permutations(range(10), 4):
        rows = tuple(sites[i] for i in indices)
        for index, pair in enumerate(PATTERNS[p]):
            found = []
            for coeff in pair:
                x = tuple(
                    sum(c * u for c, u in zip(coeff, row, strict=True)) % p
                    for row in zip(*rows, strict=True)
                )
                if x not in lookup:
                    break
                found.append(lookup[x])
            if len(found) == 2 and determinant(rows) % p:
                require(len(set(indices + tuple(found))) == 6, sites)
                return {"pattern": index, "sites": indices + tuple(found)}
    raise AssertionError((p, sites))


def violation(z, n):
    # z has zero sum modulo n. A residue sum n directly supplies counts.
    for i in range(1, n):
        if sum(i * x % n for x in z) == n:
            return i
    return None


@cache
def lift_rows(p, q, f):
    """First entry 1, last determined by the other four."""
    require(f[0] == 1 and sum(f) % p == 0, f)
    n = p * q
    rows = []
    for h in product(range(q), repeat=3):
        a, b, c = (x + p * y for x, y in zip(f[1:4], h, strict=True))
        z = (1, a, b, c, (-1 - a - b - c) % n)
        if not violation(z, n):
            rows.append(z)
    return tuple(rows)


def possible(p, q, coeff):
    n = p * q
    # Signed maximal minors give a dependence nonzero modulo each
    # prime. Every entry is nonzero mod p. For mixed p*q we do not
    # know which coordinate is a unit mod q, so try all five.
    z = tuple(coeff) + (p - 1,)
    require(all(x % p for x in z) and sum(z) % p == 0, z)
    out = set()
    for pivot in (4,) if p == q else range(5):
        order = (pivot,) + tuple(i for i in range(5) if i != pivot)
        f = tuple(z[i] * pow(z[pivot], -1, p) % p for i in order)
        for candidate in lift_rows(p, q, f):
            r = tuple(candidate[order.index(i)] for i in range(5))
            require(gcd(n, r[4]) == 1, (p, q, r))
            out.add(tuple(-x * pow(r[4], -1, n) % n for x in r[:4]))
    return sorted(out)


def check_pair(p, q, pair):
    # If x,y were simultaneous lifts, cancel the kth frame entry.
    left, right = (possible(p, q, z) for z in pair)
    witnesses = []
    n = p * q
    for x, y in product(left, right):
        for k in range(4):
            z = tuple(x[k] * y[h] - y[k] * x[h] for h in range(4) if h != k) + (
                y[k],
                -x[k],
            )
            r = violation(z, n)
            if r:
                counts = [r * a % n for a in z]
                require(sum(counts) == n and sum(c > 0 for c in counts) > 1, counts)
                witnesses.append({"omitted": k, "multiple": r, "counts": counts})
                break
        else:
            raise AssertionError((n, x, y))
    return {
        "modulus": n,
        "pattern": pair,
        "left": left,
        "right": right,
        "witnesses": witnesses,
    }


def main(path):
    data = json.loads(Path(path).read_text())["ten_orbits"]
    hits = {}
    checks = []
    for p, count in ((19, 27), (31, 1)):
        cases = data[str(p)]["canonical_extra_points"]
        require(len(cases) == count, p)
        hits[p] = [locate(p, e) for e in cases]
        for q in (19,) if p == 19 else (19, 31):
            checks.extend(check_pair(p, q, pair) for pair in PATTERNS[p])
    return {
        "occurrences": hits,
        "checks": checks,
        "lift_pairs": sum(len(row["witnesses"]) for row in checks),
    }


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_ring_composite_tens.py summary.json")
    print(json.dumps(main(sys.argv[1]), indent=2, sort_keys=True))
