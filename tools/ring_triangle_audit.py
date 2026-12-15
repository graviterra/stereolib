"""Two ideal C72H144 geometries with the same complete triangle histogram.

The lift sets are the all-interval tetrachords in fiber-music.md. Each
six-carbon cell, with twelve hydrogens, is reflected as a unit. The paired
hydrogens can exchange labels. Ordered distance triples are compared
after pooling over the twelve cell origins for fixed offsets and roles.

The default proves the histogram identity by checking each cell action
and all 144 pairs of offsets. --enumerate independently tabulates every
unordered triangle. All coordinates and squared distances use the exact
real tower from ring_ideal_exchange_audit. The models have ideal bonds
and angles. No force field or conformational stability test is implied.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter
from itertools import combinations, product
from math import comb
from typing import Any

if __package__:
    from . import ring_ideal_exchange_audit as ring
else:
    import ring_ideal_exchange_audit as ring

Supports = tuple[int, ...]
SUPPORTS = ((0, 1, 4, 6), (0, 1, 3, 7))
CELLS = 12
ATOMS = 216
Pair = tuple[int, int]
Edges = dict[Pair, ring.F]


def check(ok: bool, why: str) -> None:
    if not ok:
        raise ArithmeticError(why)


def xor_lags(sites: Supports) -> tuple[int, ...]:
    return tuple(
        sum((k in sites) != ((k + d) % CELLS in sites) for k in range(CELLS))
        for d in range(CELLS)
    )


def triangle_counts(sites: Supports, i: int, j: int) -> tuple[int, ...]:
    """Order the two XORs relative to the first cell as 00,01,10,11."""
    counts = [0] * 4
    for k in range(CELLS):
        a = k in sites
        b = (k + i) % CELLS in sites
        c = (k + j) % CELLS in sites
        counts[2 * (a != b) + (a != c)] += 1
    return tuple(counts)


def triple_identity() -> tuple[int, ...]:
    h = xor_lags(SUPPORTS[0])
    check(h == xor_lags(SUPPORTS[1]), "two-point disagreement")
    for i, j in product(range(CELLS), repeat=2):
        both = h[i] + h[j] - h[(j - i) % CELLS]
        check(both % 2 == 0, "XOR parity")
        n = both // 2
        predicted = (CELLS - h[i] - h[j] + n, h[j] - n, h[i] - n, n)
        for sites in SUPPORTS:
            check(predicted == triangle_counts(sites, i, j), "three-point counts")
    return h


def cell(j: int) -> list[int]:
    """The six parents in this cell can depend only on lift j."""
    sites = [(6 * j + offset) % 72 for offset in range(3, 9)]
    return sites + [72 + 2 * x + a for x in sites for a in range(2)]


def action(reference: ring.Frame, p: ring.Frame, sites: Supports) -> None:
    """Check a common 30° screw-free rotation and local reflection exactly."""
    for j in range(CELLS):
        for i, k in zip(cell(j), cell(j + 1), strict=True):
            x, y, z = reference[i]
            rotated = (
                ring.add(ring.mul(ring.R3, x), y),
                ring.sub(ring.mul(ring.R3, y), x),
                ring.scale(2, z),
            )
            check(
                ring.times(2, ring.minus(reference[k], reference[6])) == rotated,
                "cell turn",
            )
            if j in sites:
                # A reflection exchanges the cross-product convention for H.
                check(p[i if i < 72 else i ^ 1] == ring.mirror(reference[i]), "lift")
            else:
                check(p[i] == reference[i], "fixed cell")


def table(p: ring.Frame) -> Edges:
    return {(i, j): ring.squared(p[i], p[j]) for i, j in combinations(range(ATOMS), 2)}


def compare(a: ring.F, b: ring.F) -> int:
    return ring.sign(ring.sub(a, b))


def unordered_triangles(
    edges: Edges, keys: dict[ring.F, int]
) -> Counter[tuple[int, ...]]:
    """Shared integer IDs encode exact squared distances without rounding."""
    rows = [[0] * ATOMS for _ in range(ATOMS)]
    for (i, j), value in edges.items():
        rows[i][j] = keys[value]
    return Counter(
        tuple(sorted((rows[i][j], rows[j][k], rows[i][k])))
        for i, j, k in combinations(range(ATOMS), 3)
    )


def path_counts(links: list[Pair]) -> dict[str, int]:
    """Count unoriented three-edge paths with four distinct vertices."""
    adj = [set() for _ in range(ATOMS)]
    for i, j in links:
        adj[i].add(j)
        adj[j].add(i)
    walks = sum((len(adj[i]) - 1) * (len(adj[j]) - 1) for i, j in links)
    closed = sum(len(adj[i] & adj[j]) for i, j in links)
    check(closed % 3 == 0, "triangle count")
    return {
        "edges": len(links),
        "triangles": closed // 3,
        "walks_without_backtracking": walks,
        "paths_on_four_sites": walks - closed,
    }


def geometry(edges: Edges, target: ring.F) -> dict[str, Any]:
    # Isolate an exact level and a much wider protected contact threshold.
    threshold = ring.constant((9575 * ring.DEN) ** 2)
    near, level = [], []
    minima: dict[str, ring.F] = {}
    lo = ring.constant((9495 * ring.DEN) ** 2)
    hi = ring.constant((9655 * ring.DEN) ** 2)
    for ij, d in edges.items():
        i, j = ij
        q = ring.scale(10**6, d)
        if compare(q, threshold) < 0:
            check(compare(q, lo) < 0, "readout too near the contact threshold")
            near.append(ij)
        else:
            check(compare(q, hi) > 0, "readout too near the contact threshold")
        if compare(d, target) == 0:
            level.append(ij)
        if ring.exchange.hops(i, j) >= 3:
            key = ("CC", "CH", "HH")[(i >= 72) + (j >= 72)]
            if key not in minima or compare(d, minima[key]) < 0:
                minima[key] = d
    return {
        "minimum_length_ticks_at_least_three_bonds": {
            k: ring.floor_ticks((v, ring.ZERO), "length") for k, v in minima.items()
        },
        "isolated_pairs": level,
        "isolated_graph": path_counts(level),
        "contact_graph": path_counts(near),
    }


def audit(enumerate_all: bool = False) -> dict[str, Any]:
    """Produce an exact certificate and optionally recheck by brute force."""
    h = triple_identity()
    check(
        sorted(i for j in range(CELLS) for i in cell(j)) == list(range(ATOMS)),
        "cell partition",
    )
    ref = ring.ideal(0)
    target = ring.squared(ref[5], ref[11])
    poses = []
    tables = []
    for sites in SUPPORTS:
        p = ring.ideal(sum(1 << i for i in sites))
        action(ref, p, sites)
        edges = table(p)
        tables.append(edges)
        poses.append({"support": sites, **geometry(edges, target)})
    counts = Counter(tables[0].values())
    check(counts == Counter(tables[1].values()), "pair histograms disagree")
    check(min(ring.sign(d) for d in counts) == 1, "coincident sites")
    # Distinct coefficients are used only as exact equality witnesses.
    # Taking isolated edges and threshold comparisons uses field order.
    for field in ("isolated_graph", "contact_graph"):
        u, v = (p[field] for p in poses)
        check(
            u["triangles"] == v["triangles"] and u["edges"] == v["edges"],
            "pair or triangle counts differ",
        )
        check(
            u["paths_on_four_sites"] != v["paths_on_four_sites"], "missing obstruction"
        )
    report: dict[str, Any] = {
        "model": "Ideal tetrahedral carbon rings with exchangeable hydrogen pairs",
        "atoms": ATOMS,
        "cell_roles": 18,
        "offset_pairs": CELLS**2,
        "xor_counts": h,
        "equal_pair_histogram_size": sum(counts.values()),
        "equal_unordered_triangle_histogram_size": comb(ATOMS, 3),
        "tick_angstrom": "1e-12",
        "isolated_length_ticks": ring.floor_ticks((target, ring.ZERO), "length"),
        "contact_threshold_angstrom": "9.575",
        "protected_additive_error_angstrom": "0.080",
        "poses": poses,
    }
    if enumerate_all:
        keys = {d: i for i, d in enumerate(counts)}
        a, b = (unordered_triangles(t, keys) for t in tables)
        check(
            a == b and sum(a.values()) == comb(ATOMS, 3),
            "enumerated triangle disagreement",
        )
        report["exhaustive_triangle_check"] = True
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--enumerate", action="store_true")
    print(json.dumps(audit(parser.parse_args().enumerate), indent=2))
