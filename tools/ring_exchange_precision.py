"""Perturbations of optimal hydrogen assignments on the 72-carbon pair.

Compare two ways to export decimal frames. The historical XYZ routine
rounds the normalized carbons before completing hydrogens with floats.
The ideal routine rounds the final field coordinates exactly once. The
integer problem at each precision is solved without any numerical tolerance.
"""

import json
from itertools import combinations, product
from typing import TypeAlias

if __package__:
    from . import ring_bottleneck_audit as solver
    from . import ring_exchange_audit as legacy
    from . import ring_ideal_exchange_audit as ideal
else:
    import ring_bottleneck_audit as solver
    import ring_exchange_audit as legacy
    import ring_ideal_exchange_audit as ideal

check = solver.check
Point = solver.Point
Provenance: TypeAlias = dict[solver.Pair, tuple[int, solver.Metric, solver.Entry]]


def nearest(x: ideal.F, scale: int) -> int:
    """Round x/DEN to the nearest lattice point, with ties toward +infinity."""
    numerator = ideal.scale(2 * scale, x)

    def above(k: int) -> bool:
        threshold = ideal.constant((2 * k - 1) * ideal.DEN)
        return ideal.sign(ideal.sub(numerator, threshold)) >= 0

    lo, hi = -100 * scale, 100 * scale
    check(above(lo) and not above(hi), "coordinate out of range")
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if above(mid):
            lo = mid
        else:
            hi = mid
    return lo


def frames(digits: int, direct: bool) -> list[list[Point]]:
    k = 10**digits
    if direct:
        return [
            [(nearest(x, k), nearest(y, k), nearest(z, k)) for x, y, z in frame]
            for frame in ideal.frames()
        ]

    def rounded(a: float) -> int:
        return int(f"{a:.{digits}f}".replace(".", ""))

    return [
        [(rounded(x), rounded(y), rounded(z)) for x, y, z in frame]
        for frame in legacy.frames()
    ]


def graph(info: Provenance) -> solver.Graph:
    g: solver.Graph = [[] for _ in range(2 * legacy.N)]
    for u, v in info:
        g[u].append(v)
    return g


def closure(g: solver.Graph) -> list[int]:
    """Boolean transitive closure, one Python integer per row."""
    rows = [(1 << u) | sum(1 << v for v in vs) for u, vs in enumerate(g)]
    for k, reachable in enumerate(rows):
        for u, row in enumerate(rows):
            if (row >> k) & 1:
                rows[u] |= reachable
    return rows


def pool(digits: int, direct: bool) -> solver.Report:
    first, second = frames(digits, direct)
    scale = 10**digits
    swaps = [(i, i + 1) for i in range(legacy.N, len(first), 2)]
    info: Provenance = {}
    limits: dict[tuple[int, solver.Metric], solver.Pair] = {}
    result: solver.Report = {
        "digits": digits,
        "input": "ideal_rounded_once" if direct else "legacy_export",
        "floors": {},
    }
    # Prefer the two short ordinary-length tests when extracting a conflict.
    for metric in solver.METRICS:
        for r in (4, 5, 2, 3, 6, 7, 8, 38):
            pairs = [
                p for p in combinations(range(len(first)), 2) if legacy.hops(*p) <= r
            ]
            instance = solver.Problem(first, second, swaps, pairs, scale)
            cert = solver.solve(instance, metric)
            solver.verify(instance, metric, cert)
            result["floors"][f"{metric}_{r}"] = cert["floor_ticks"]
            limit = cert["squared_integers"]
            limits[r, metric] = limit
            _, arcs = solver.implications(instance, metric)
            for edge, entry in arcs.items():
                if solver.compare(metric, entry.gap, limit) > 0:
                    info.setdefault(edge, (r, metric, entry))
        check(
            solver.compare(metric, limits[8, metric], limits[38, metric]) == 0,
            "need intermediate radii above eight",
        )

    g = graph(info)
    rows = closure(g)
    banned = {u for u, row in enumerate(rows) if (row >> (u ^ 1)) & 1}
    failed = [u for u in sorted(banned) if u ^ 1 in banned]
    if failed:
        arcs = {edge: entry for edge, (_, _, entry) in info.items()}

        def witness(start: int) -> list[solver.Report]:
            proof = []
            for u, v, i, j in solver.path(g, arcs, start):
                r, metric, entry = info[u, v]
                proof.append(
                    {
                        "edge": [u, v],
                        "radius": r,
                        "metric": metric,
                        "pair": [i, j],
                        "cost": entry.gap,
                        "bound": limits[r, metric],
                    }
                )
            return proof

        certificates = [(witness(u), witness(u ^ 1)) for u in failed if u % 2 == 0]
        result["contradiction"] = min(certificates, key=lambda p: len(p[0]) + len(p[1]))
        result["common_masks"] = []
        return result

    required = {u ^ 1 for u in banned}
    free = [
        j for j in range(legacy.N) if 2 * j not in banned and 2 * j + 1 not in banned
    ]
    check(len(free) <= 16, "unexpected large common fiber")
    masks = []
    for choice in product((0, 1), repeat=len(free)):
        selected = required | {2 * j + b for j, b in zip(free, choice, strict=True)}
        if all(v in selected for u in selected for v in g[u]):
            masks.append(sorted(u // 2 for u in selected if u % 2))
    check(bool(masks), "no mask despite consistent closure")
    result["common_masks"] = masks
    return result


def audit() -> solver.Report:
    reports = [pool(d, direct) for direct in (False, True) for d in (9, 10, 11)]
    counts = [len(r["common_masks"]) for r in reports]
    check(counts[:3] == [1, 2, 0], "legacy sensitivity result changed")
    check(counts[3:] == [2, 0, 1], "direct sensitivity result changed")
    return {"ticks_per_unit": solver.TICKS, "cases": reports, "counts": counts}


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2, sort_keys=True))
