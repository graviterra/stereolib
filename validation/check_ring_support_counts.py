"""Recover signed lift counts from the full Boolean table of exact E supports.

Compare ranked convolutions to direct subset sums, explicit kernel vectors
and ordered pairs, and the project's original scalar ring solver.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from itertools import product
from math import isqrt
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ring_overlap import solve
from ring_support_counts import recover as ranked_counts

FIXTURE = ROOT / "validation/fixtures/ring-support-c68.json"


def recover(feasible: list[bool]) -> list[int]:
    """Use only support bits. Sanity checks do not establish representability."""
    size = len(feasible)
    if not size or size & (size - 1) or not feasible[0]:
        raise ValueError("expected all subsets and feasible empty support")
    counts = [1] + [0] * (size - 1)
    for a in range(1, size):
        b = (a - 1) & a
        cross = 0
        while b:
            cross += counts[b] * counts[a ^ b]
            b = (b - 1) & a
        if feasible[a]:
            root = isqrt(1 + cross)
            if root**2 != 1 + cross:
                raise ValueError("nonintegral signing count")
            counts[a] = 1 + root
        elif cross:
            raise ValueError("disjoint feasible supports have infeasible union")
    if counts != ranked_counts(feasible):
        raise AssertionError(("ranked subset convolution", feasible))
    return counts


def sign_masks(n: int, rows: list[list[int]]) -> list[list[int]]:
    """Each negative-coordinate mask identifies one signing on a fixed support."""
    signs = [[] for _ in range(1 << n)]
    for x in product((-1, 0, 1), repeat=n):
        if any(sum(a * b for a, b in zip(row, x, strict=True)) for row in rows):
            continue
        support = sum(1 << i for i, s in enumerate(x) if s)
        negatives = sum(1 << i for i, s in enumerate(x) if s < 0)
        signs[support].append(negatives)
    return signs


def audit_kernel(n: int, rows: list[list[int]]) -> list[int]:
    signs = sign_masks(n, rows)
    counts = recover([bool(cell) for cell in signs])
    if counts != list(map(len, signs)):
        raise AssertionError(("support counts", rows))
    for a, cell in enumerate(signs):
        disagreements = Counter(x ^ y for x in cell for y in cell)
        b = a
        while True:
            if disagreements[b] != counts[b] * counts[a ^ b]:
                raise AssertionError(("disagreement set", rows, a, b))
            if not b:
                break
            b = (b - 1) & a
    return counts


def graph_counts(n: int, cores: list) -> list[int]:
    """Check the restored Z multiplicities against every solver call."""
    k = len(cores)
    lifts = []
    for mask in range(1 << k):
        request = [
            (u, v, w, "E" if mask & (1 << i) else "Z")
            for i, (u, v, w, _) in enumerate(cores)
        ]
        lifts.append(solve(n, request)["lifts"])
    counts = recover(list(map(bool, lifts)))
    restored = [c << (k - a.bit_count()) for a, c in enumerate(counts)]
    if restored != lifts:
        raise AssertionError(("graph lift counts", n, cores))
    return restored


def fixture_replay() -> dict:
    data = json.loads(FIXTURE.read_text(encoding="utf-8"))
    edges = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1)]
    if [(u, v) for u, v, _, _ in data["cores"]] != edges:
        raise AssertionError("unexpected path ordering")
    # All three path sums must coincide. Subtract A from each of B and C.
    w = [v for _, _, v, _ in data["cores"]]
    rows = [[-w[0], -w[1], *w[2:4], 0, 0, 0, 0], [-w[0], -w[1], 0, 0, *w[4:]]]
    direct = audit_kernel(8, rows)
    lifts = graph_counts(**data)
    if lifts != [c << (8 - a.bit_count()) for a, c in enumerate(direct)]:
        raise AssertionError("signed path kernels disagree with the graph solver")
    feasible = sum(map(bool, lifts))
    if feasible != 16 or sum(lifts) != 1440 or solve(**data)["lifts"] != 1440:
        raise AssertionError("incorrect fixture totals")
    return {"words": len(lifts), "feasible": feasible, "lifts": sum(lifts)}


def restricted_domain() -> dict:
    """Two blocks of two letters each. Allow only EE and ZZ within a block."""
    visible = (0, 3, 12, 15)
    left = audit_kernel(4, [[1, 1, 1, 1]])
    right = audit_kernel(4, [[1, 1, 2, 2]])
    if not all(left[a] and right[a] for a in visible) or (left[15], right[15]) != (
        6,
        4,
    ):
        raise AssertionError("restricted-domain counterexample failed")
    return {
        "common_feasible_queries": len(visible),
        "all_E_counts": [left[15], right[15]],
    }


def cross_support() -> dict:
    """The two supports each have one signing up to reversal."""
    distances = []
    for value in (43, 75):
        rows = [[85, value, 1, 4, 16, 64]]
        counts = audit_kernel(6, rows)
        if {a: c for a, c in enumerate(counts) if c} != {0: 1, 61: 2, 62: 2}:
            raise AssertionError("unexpected common counts")
        signs = sign_masks(6, rows)
        # The minimum over reversals is invariant under site sign flips.
        distances.append(
            min(((x ^ y) & (61 & 62)).bit_count() for x in signs[61] for y in signs[62])
        )
    if distances != [1, 2]:
        raise AssertionError("lost the cross-support obstruction")
    return {"supports": [0, 61, 62], "minimum_overlap_disagreements": distances}


def input_checks() -> dict:
    # The four pairs give four proper ordered splits of the full set,
    # each contributing 2*2. The required discriminant term is 17.
    impossible = [a in (0, 3, 12, 5, 10, 15) for a in range(16)]
    for bad in (
        None,
        [],
        [False],
        [True] * 3,
        [1],
        [True, "false"],
        [True, None],
        [True, True, True, False],
        impossible,
    ):
        try:
            ranked_counts(bad)
        except ValueError:
            continue
        raise AssertionError(("invalid table accepted", bad))

    # Passing the recurrence alone does not establish representability.
    # Supports 12 and 13 would imply 23 by cancelling their common site.
    nonlinear = [a in (0, 3, 5) for a in range(8)]
    if recover(nonlinear) != [1, 0, 0, 2, 0, 2, 0, 0]:
        raise AssertionError("unexpected recurrence values")
    return {"rejected_radicand": 17, "passes_recurrence_only": [0, 3, 5]}


def main() -> None:
    rng = Random(20261215)
    systems = supports = disagreements = graph_words = 0
    for n in range(9):
        matrices = [[], [[0] * n], [[1] * n]]
        for m in (1, 1, 2, 3, 4):
            matrices.append([[rng.randint(-2, 2) for _ in range(n)] for _ in range(m)])
        for rows in matrices:
            audit_kernel(n, rows)
            systems += 1
            supports += 2**n
            disagreements += 3**n
    graphs = 24
    for i in range(graphs):
        n = rng.randint(2, 7)
        cores = [
            (*rng.sample(range(n), 2), rng.randint(1, 4), "?") for _ in range(3 + i % 4)
        ]
        graph_words += len(graph_counts(n, cores))
    report = {
        "seed": 20261215,
        "linear_systems": systems,
        "supports": supports,
        "support_disagreement_sets": disagreements,
        "multigraphs": graphs,
        "multigraph_words": graph_words,
        "fixture": fixture_replay(),
        "restricted_domain": restricted_domain(),
        "cross_support": cross_support(),
        "input_checks": input_checks(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
