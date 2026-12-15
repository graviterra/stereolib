"""Identify an ideal C72H144 lift class with one four-site graph statistic.

Join every pair of the 216 atoms at distance below 27.67463 angstrom.
Count simple paths of three edges, up to reversal, allowing extra edges.
--decode takes this integer and returns the least lift word under rotation,
reversal and complement. This lookup assumes the ideal model up to the
reported distance errors. It does not establish chemical plausibility.
With --mixed the middle edge must be shorter than 13.9434 angstrom
and the outer edges shorter than 28.310159 angstrom. --sweep checks
all single-threshold intervals for distinguishability.

The default builds a fresh lookup table from exact distance templates.
Hydrogen labels exchange when a cell is reflected. Cell roles and lift
words are used only to construct the table, never to identify the graph.
"""

from __future__ import annotations

import argparse
import json
from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Iterator
from functools import cmp_to_key
from itertools import combinations, pairwise, product
from math import comb
from typing import Any

if __package__:
    from . import ring_triangle_audit as t
    from . import ring_unlabelled_audit as u
else:
    import ring_triangle_audit as t
    import ring_unlabelled_audit as u

r = t.ring
C = t.CELLS
M = 18
N = C * M
SCALE = 1000000
LIMIT = 27674630
OUTER = 28310159
MIDDLE = 13943400
EDGE = 20710000
Template = tuple[int, int]
Edge = tuple[int, int]
Table = dict[Template, list[tuple[int, int, r.F]]]
Patterns = dict[Template, list[Edge]]
Distances = dict[Template, Counter[r.F]]


def compare(x: r.F, threshold: int) -> int:
    return t.compare(r.scale(SCALE**2, x), r.constant((threshold * r.DEN) ** 2))


def templates(base: r.Frame) -> tuple[Distances, Table]:
    """One cell pair per lag and relative sign, by the verified cell action."""
    for j in range(C):
        t.action(base, r.ideal(1 << j), (j,))
    # A hydrogen depends only on its parent and the two neighboring C.
    for j in range(C):
        for i in t.cell(j)[:6]:
            for k in ((i - 1) % 72, i, (i + 1) % 72):
                t.check(k % 6 != 5 or k // 6 == j, "lift dependence outside cell")
    hist: Distances = {}
    table: Table = {}
    p = [base[i] for i in t.cell(0)]
    for d in range(C // 2 + 1):
        for flip in range(1 + int(d > 0)):
            q = [r.mirror(base[i]) if flip else base[i] for i in t.cell(d)]
            counts: Counter[r.F] = Counter()
            entries = []
            for a, b in product(range(M), repeat=2):
                if not d and a >= b:
                    continue
                x = r.squared(p[a], q[b])
                counts[x] += 1
                entries.append((a, b, x))
            hist[d, flip] = counts
            table[d, flip] = entries
    return hist, table


def patterns(table: Table, predicate: Callable[[r.F], bool]) -> Patterns:
    return {k: [(a, b) for a, b, x in row if predicate(x)] for k, row in table.items()}


def bounds(values: list[r.F], threshold: int, margin: int) -> list[int]:
    n = sum(compare(x, threshold) < 0 for x in values)
    lo, hi = values[n - 1], values[n]
    t.check(
        compare(lo, threshold - margin) < 0 and compare(hi, threshold + margin) > 0,
        "robustness",
    )
    return [r.floor_ticks((x, r.ZERO), "length") for x in (lo, hi)]


def support(word: int) -> t.Supports:
    return tuple(i for i in range(C) if word >> i & 1)


def histogram(hist: Distances, h: tuple[int, ...]) -> Counter[r.F]:
    """At the antipodal lag each unordered cell pair occurs twice."""
    out: Counter[r.F] = Counter()
    for (d, flip), counts in hist.items():
        n = h[d] if flip else C - h[d]
        if 2 * d == C:
            t.check(n % 2 == 0, "antipodal count")
            n //= 2
        if n:
            for x, k in counts.items():
                out[x] += n * k
    t.check(out.total() == comb(N, 2), "pair total")
    return out


def links(pattern: Patterns, word: int) -> Iterator[Edge]:
    for d in range(C // 2 + 1):
        for i in range(C // 2 if 2 * d == C else C):
            j = (i + d) % C
            flip = ((word >> i) ^ (word >> j)) & 1
            for a, b in pattern[d, flip]:
                yield i * M + a, j * M + b


def complement(far: Patterns, word: int) -> list[int]:
    """Bit masks for the sparse graph of pairs outside the threshold."""
    adj = [0] * N
    for i, j in links(far, word):
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    return adj


def paths(adj: list[int]) -> int:
    """Count paths in the complement of the supplied simple graph."""
    n = len(adj)
    m = [x.bit_count() for x in adj]
    # In the dense graph each middle edge uv gives (deg u-1)(deg v-1)
    # walks. Subtract three walks per triangle to require distinct ends.
    excess = [n - 2 - d for d in m]
    walks = (sum(excess) ** 2 - sum(k * k for k in excess)) // 2
    closed = 0
    for i, mask in enumerate(adj):
        higher = mask >> (i + 1)
        while higher:
            bit = higher & -higher
            j = i + bit.bit_length()
            higher ^= bit
            walks -= excess[i] * excess[j]
            closed += (mask & adj[j]).bit_count()
    # Inclusion-exclusion over nonedges inside a three-site set.
    triangles = (
        comb(n, 3) - sum(m) // 2 * (n - 2) + sum(comb(k, 2) for k in m) - closed // 3
    )
    return walks - 3 * triangles


def verify_frame(base: r.Frame, word: int, hist: Distances, far: Patterns) -> None:
    """Independent all-atom reading from the original labelled coordinates."""
    p = r.ideal(word)
    t.action(base, p, support(word))
    labels = [
        i ^ 1 if i >= 72 and word >> j & 1 else i for j in range(C) for i in t.cell(j)
    ]
    t.check(sorted(labels) == list(range(N)), "hydrogen permutation")
    edges = t.table(p)
    actual = [0] * N
    for i, j in combinations(range(N), 2):
        a, b = sorted((labels[i], labels[j]))
        if compare(edges[a, b], LIMIT) >= 0:
            actual[i] |= 1 << j
            actual[j] |= 1 << i
    t.check(actual == complement(far, word), "reflected graph disagrees")
    h = t.xor_lags(support(word))
    t.check(Counter(edges.values()) == histogram(hist, h), "pair histogram disagrees")
    links = [ij for ij, x in edges.items() if compare(x, LIMIT) < 0]
    t.check(
        paths(actual) == t.path_counts(links)["paths_on_four_sites"],
        "path count disagrees",
    )


def verify_triangles(words: list[int]) -> None:
    """Equal XOR counts force every role- and offset-resolved triangle deck."""
    x, y = map(support, words)
    t.check(t.xor_lags(x) == t.xor_lags(y), "different lift lags")
    for i, j in product(range(C), repeat=2):
        t.check(
            t.triangle_counts(x, i, j) == t.triangle_counts(y, i, j),
            "triple disagreement",
        )


def mixed_paths(far: list[int], middle: Patterns, w: int) -> int:
    """Every middle edge also meets the outer threshold."""
    near = [((1 << N) - 1) ^ x ^ (1 << i) for i, x in enumerate(far)]
    excess = [x.bit_count() - 1 for x in near]
    return sum(
        excess[i] * excess[j] - (near[i] & near[j]).bit_count()
        for i, j in links(middle, w)
    )


def sweep_profile(table: Table, rank: dict[r.F, int], w: int) -> list[int]:
    """Insert pairs in exact length order, recording after each tie group."""
    order: list[list[Edge]] = [[] for _ in rank]
    for d in range(C // 2 + 1):
        for i in range(C // 2 if 2 * d == C else C):
            j = (i + d) % C
            flip = ((w >> i) ^ (w >> j)) & 1
            for a, b, x in table[d, flip]:
                order[rank[x]].append((i * M + a, j * M + b))
    neighbors: list[list[int]] = [[] for _ in range(N)]
    bits = [0] * N
    degrees = [0] * N
    counts = []
    count = 0
    for group in order:
        for i, j in group:
            # New middle-edge walks, then walks using the new edge at
            # either end. Each shared neighbor closes one of each kind.
            count += degrees[i] * degrees[j] - 3 * (bits[i] & bits[j]).bit_count()
            for v in (i, j):
                count += sum(map(degrees.__getitem__, neighbors[v])) - degrees[v]
            degrees[i] += 1
            degrees[j] += 1
            neighbors[i].append(j)
            neighbors[j].append(i)
            bits[i] |= 1 << j
            bits[j] |= 1 << i
        counts.append(count)
    return counts


def shell_collision(
    table: Table,
    rank: dict[r.F, int],
    shell: int,
    selected: dict[int, list[Edge]],
) -> dict[str, Any]:
    """Admit all shorter lengths and exactly two edges tied at this length."""
    far = patterns(table, lambda x: rank[x] >= shell)
    tied = patterns(table, lambda x: rank[x] == shell)
    t.check(len({u.canonical(w) for w in selected}) == 2, "equivalent words")
    counts = set()
    for w, chosen in selected.items():
        t.check(
            len(set(chosen)) == 2 and set(chosen) <= set(links(tied, w)),
            "shell witness",
        )
        adj = complement(far, w)
        for i, j in chosen:
            adj[i] &= ~(1 << j)
            adj[j] &= ~(1 << i)
        counts.add(paths(adj))
    t.check(len(counts) == 1, "partial shell did not collide")
    return {"included_edges_by_word": selected, "path_count": counts.pop()}


def optimal_radius(
    table: Table, rank: dict[r.F, int], reps: list[int], width: r.Gap
) -> dict[str, Any]:
    """Sharp supremum for one threshold and one path count.

    Let e be half the widest separating gap. For any separating threshold
    T the lower shell can reach T under closed error e, or the upper can
    move strictly below T. This allows an arbitrary subset of either
    interior shell at the corresponding boundary. For the two outer
    boundaries simply drop the whole lower shell or add the whole upper.
    These perturbations are independent errors on an additive table.
    They need not be distances realizable by atom displacements.
    """
    outer = {}
    for n in (872, 876):
        far = patterns(table, lambda x, cut=n: rank[x] >= cut)
        seen = {}
        for w in reps:
            key = paths(complement(far, w))
            if key in seen:
                outer[n] = {"words": [seen[key], w], "path_count": key}
                break
            seen[key] = w
    t.check(len(outer) == 2, "missing outer collision")
    return {
        "model": "independent additive pair errors, strict distance threshold",
        "supremum_floor_ticks_1e-12_angstrom": r.floor_ticks(width, "length") // 2,
        "attained_for_closed_error_bounds": False,
        "outer_gap_collisions": outer,
        "partial_shell_collisions_zero_based": {
            873: shell_collision(
                table,
                rank,
                873,
                {15: [(28, 137), (46, 155)], 23: [(82, 191), (83, 190)]},
            ),
            874: shell_collision(
                table,
                rank,
                874,
                {3: [(88, 194), (105, 215)], 5: [(7, 106), (106, 212)]},
            ),
        },
    }


def sweep(
    table: Table, values: list[r.F], pairs: list[list[int]], reps: list[int]
) -> dict[str, Any]:
    rank = {x: i for i, x in enumerate(values)}
    possible = set(range(1, len(values)))
    for a, b in pairs:
        left, right = (sweep_profile(table, rank, w) for w in (a, b))
        possible = {n for n in possible if left[n - 1] != right[n - 1]}
    success = []
    for n in sorted(possible):
        far = patterns(table, lambda x, cut=n: rank[x] >= cut)
        found = set()
        for w in reps:
            key = paths(complement(far, w))
            if key in found:
                break
            found.add(key)
        else:
            success.append(n)
    widths = {n: (values[n], values[n - 1]) for n in possible}

    def widest(indices: Iterable[int]) -> int:
        return max(
            indices, key=cmp_to_key(lambda i, j: r.compare_length(widths[i], widths[j]))
        )

    t.check(success == [873, 874, 875] and widest(success) == 874, "separating gaps")
    return {
        "interior_gaps": len(values) - 1,
        "separate_all_doublets": sorted(possible),
        "separate_all_classes": success,
        "widest_for_doublets": widest(possible),
        "widest_for_all_classes": widest(success),
        "single_threshold_optimum": optimal_radius(table, rank, reps, widths[874]),
    }


def audit(run_sweep: bool = False) -> dict[str, Any]:
    base = r.ideal(0)
    hist, table = templates(base)
    values = sorted(set().union(*hist.values()), key=cmp_to_key(t.compare))
    t.check(
        all(t.compare(x, y) < 0 for x, y in pairwise(values)), "duplicate length codes"
    )
    far = patterns(table, lambda x: compare(x, LIMIT) >= 0)
    outer = patterns(table, lambda x: compare(x, OUTER) >= 0)
    middle = patterns(table, lambda x: compare(x, MIDDLE) < 0)
    short = {x for x in values if compare(x, EDGE) < 0}
    verify_frame(base, 83, hist, far)
    by_hist: dict[frozenset[tuple[r.F, int]], list[int]] = defaultdict(list)
    lookup = {}
    mixed = {}
    dual = set()
    reps = sorted({u.canonical(w) for w in range(1 << C)})
    for w in reps:
        counts = histogram(hist, t.xor_lags(support(w)))
        by_hist[frozenset(counts.items())].append(w)
        lookup[paths(complement(far, w))] = w
        adj = complement(outer, w)
        dual.add((sum(counts[x] for x in short), paths(adj)))
        mixed[mixed_paths(adj, middle, w)] = w
    t.check(
        len(reps) == len(lookup) == len(mixed) == len(dual) == 122
        and len(by_hist) == 118,
        "class inventory",
    )
    pairs = [v for v in by_hist.values() if len(v) > 1]
    for pair in pairs:
        verify_triangles(pair)
    ordered = sorted(lookup)
    return {
        "model": "Ideal C72H144 lift family, all 216 sites, arbitrary relabelling",
        "threshold_angstrom": "27.67463",
        "absolute_error_angstrom": "0.00942",
        "distinct_lengths": len(values),
        "adjacent_lengths_floor_ticks_1e-12_angstrom": bounds(values, LIMIT, 9420),
        "classes": len(reps),
        "distinct_pair_and_triangle_histograms": len(by_hist),
        "coincident_histogram_pairs": pairs,
        "path_count_range": [ordered[0], ordered[-1]],
        "minimum_path_count_gap": min(b - a for a, b in pairwise(ordered)),
        "representative_by_path_count": dict(sorted(lookup.items())),
        "mixed": {
            "outer_angstrom": "28.310159",
            "middle_angstrom": "13.9434",
            "absolute_error_angstrom": "0.016046",
            "outer_floor_ticks_1e-12_angstrom": bounds(values, OUTER, 16046),
            "middle_floor_ticks_1e-12_angstrom": bounds(values, MIDDLE, 16046),
            "minimum_path_count_gap": min(b - a for a, b in pairwise(sorted(mixed))),
            "representative_by_path_count": dict(sorted(mixed.items())),
        },
        "two_features": {
            "edge_threshold_angstrom": "20.710",
            "path_threshold_angstrom": "28.310159",
            "absolute_error_angstrom": "0.016046",
            "edge_floor_ticks_1e-12_angstrom": bounds(values, EDGE, 16046),
            "distinct_signatures": len(dual),
        },
        **({"sweep": sweep(table, values, pairs, reps)} if run_sweep else {}),
    }


def decode(count: int, mixed: bool = False) -> int:
    result = audit()
    lookup = (result["mixed"] if mixed else result)["representative_by_path_count"]
    if count not in lookup:
        raise ValueError("no ideal class has this path count")
    return lookup[count]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--decode", type=int, metavar="COUNT")
    mode.add_argument("--sweep", action="store_true")
    parser.add_argument(
        "--mixed", action="store_true", help="decode the mixed-threshold count"
    )
    args = parser.parse_args()
    if args.mixed and args.decode is None:
        parser.error("--mixed requires --decode COUNT")
    try:
        out = (
            audit(args.sweep)
            if args.decode is None
            else {"representative": decode(args.decode, args.mixed)}
        )
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(out, indent=2))
