"""Lift the two maximal binary ranks to all powers of two.

Pass summary.json from check_ring_prism_search.py. For each five-subset
a unit minor leaves one scalar in the binary kernel. Its maximum order e
is finite. Checking every kernel word at ep suffices at every 2^a p.
"""

import json
import sys
from collections import Counter
from itertools import combinations, product
from math import gcd
from pathlib import Path

from check_ring_mixed_tens import BINARY, dependencies, determinant, require

LIFTS = {
    19: {
        4: (61, 43, 29, 10),
        5: (2, 33, 13, 54),
        7: (12, 25, 13, 5),
        8: (4, 14, 35, 29),
        9: (46, 27, 34, 11),
    },
    31: {
        4: (3, 1, 1, 2, 0),
        5: (2, 1, 1, 0, 2),
        7: (0, 3, 1, 1, 2),
        9: (2, 3, 1, 2, 1),
    },
}


def labels(p):
    """Read low bits first, lifting just the sites outside the binary frame."""
    width = 4 if p == 19 else 5
    rows = []
    for i, word in enumerate(BINARY[p]):
        bits = tuple((word >> j) & 1 for j in range(width))
        lifted = LIFTS[p].get(i, bits)
        require(tuple(x % 2 for x in lifted) == bits, (p, i))
        rows.append((1, *lifted))
    return rows


def local_kernel(rows):
    """Return the generator on four selected coordinates and the order bound."""
    for cols in combinations(range(len(rows[0])), 4):
        projected = tuple(tuple(v[j] for j in cols) for v in rows)
        g = tuple(
            (-1) ** i * determinant(projected[:i] + projected[i + 1 :])
            for i in range(5)
        )
        if not any(x % 2 for x in g):
            continue
        values = [
            sum(x * y for x, y in zip(g, col, strict=True))
            for col in zip(*rows, strict=True)
        ]
        require(all(values[j] == 0 for j in cols), (rows, cols))
        h = gcd(*values)
        require(h > 0, rows)
        return g, h & -h
    raise AssertionError(("no odd minor", rows))


def verify(p, extra):
    lifted = labels(p)
    orders = Counter()
    tested = 0
    for group, u in dependencies(p, extra).items():
        g, e = local_kernel([lifted[i] for i in group])
        orders[e] += 1
        for r, t in product(range(p), range(e)):
            counts = tuple(
                (e * r * x + p * t * y) % (p * e) for x, y in zip(u, g, strict=True)
            )
            require(sum(counts) != p * e, (p, group, e, r, t, counts))
            tested += 1
    return {"order_counts": dict(orders), "residue_tests": tested}


def main(path):
    data = json.loads(Path(path).read_text())["ten_orbits"]
    return {p: verify(p, data[str(p)]["canonical_extra_points"][0]) for p in LIFTS}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_ring_power_tens.py summary.json")
    print(json.dumps(main(sys.argv[1]), indent=2, sort_keys=True))
