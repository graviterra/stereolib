"""Reconstruct integer jumps from Boolean E/Z tables and replay every word.

Run with Python 3.10+ from any directory. The independent forward oracle is
the original ring overlap solver, which counts both shoulder signs at Z sites.
"""

from __future__ import annotations

import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ring_overlap import solve
from ring_support_inverse import equation, realize

FIXTURE = ROOT / "output/six-vertex-manuscript/ring-overlap/examples/unknown.json"
Edges = list[tuple[int, int]]


def counts(n: int, edges: Edges, jumps: list[int]) -> list[int]:
    """Count directly, with bit i set for E on edge i."""
    if len(jumps) != len(edges) or any(type(w) is not int or w <= 0 for w in jumps):
        raise AssertionError(("invalid reconstructed jumps", edges, jumps))
    lifts = []
    for mask in range(1 << len(edges)):
        cores = [
            (u, v, jumps[i], "E" if mask & (1 << i) else "Z")
            for i, (u, v) in enumerate(edges)
        ]
        lifts.append(solve(n, cores)["lifts"])
    return lifts


def check(n: int, edges: Edges, expected: list[int]) -> list[int]:
    """The inverse sees only the support bits. Its jump values need not be unique."""
    jumps = realize(n, edges.copy(), list(map(bool, expected)))
    if jumps is None:
        raise AssertionError(("rejected realizable table", n, edges, expected))
    actual = counts(n, edges, jumps)
    if actual != expected:
        mask = next(i for i, k in enumerate(actual) if k != expected[i])
        raise AssertionError(
            ("wrong lifts", edges, jumps, mask, expected[mask], actual[mask])
        )
    return jumps


def signed_states(jumps: list[int]) -> set[tuple[int, ...]]:
    """Check the three path sums directly. A zero retains two Z shoulder signs."""
    states = set()
    for state in product((-1, 0, 1), repeat=8):
        d = [s * w for s, w in zip(state, jumps, strict=True)]
        if sum(d[:2]) == sum(d[2:4]) == sum(d[4:]):
            states.add(state)
    return states


def pair_lifts(edges: Edges, jumps: list[int]) -> dict[str, int]:
    """Delete one whole path and count all-E lifts on the other two."""
    rows = {}
    for pair in ("AB", "AC", "BC"):
        cores = [
            (u, v, w, "E")
            for (u, v), w, path in zip(edges, jumps, "AABBCCCC", strict=True)
            if path in pair
        ]
        rows[pair] = solve(7, cores)["lifts"]
    return rows


def deleted_paths(edges: Edges, original: list[int], lifts: list[int]) -> dict:
    """Even the full labelled solution set need not determine deletion tables."""
    states = signed_states(original)
    if len(states) != 63 or sum(2 ** s.count(0) for s in states) != sum(lifts):
        raise AssertionError("unexpected signed state census")
    pairs = pair_lifts(edges, original)
    if pairs != {"AB": 4, "AC": 2, "BC": 6}:
        raise AssertionError(("unexpected pair counts", pairs))
    report = {"common_signed_states": len(states), "original_all_E": pairs}
    for name, weights in (
        ("site_8_only", [*original[:-1], 130]),
        ("two_sizes", [2, 2, 3, 3, 2, 2, 2, 3]),
    ):
        if signed_states(weights) != states or counts(7, edges, weights) != lifts:
            raise AssertionError(("different full solution set", name))
        pairs = pair_lifts(edges, weights)
        if pairs != {"AB": 4, "AC": 0, "BC": 0}:
            raise AssertionError(("unexpected alternative pair counts", name, pairs))
        report[name] = {"jumps": weights, "all_E": pairs}
    return report


def fixture_replay() -> dict:
    # The generated output directory is absent in some checkouts.
    edges = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1)]
    original = [128, 128, 130, 130, 129, 129, 129, 131]
    fixture = {
        "n": 7,
        "cores": [[u, v, w, "?"] for (u, v), w in zip(edges, original, strict=True)],
    }
    if FIXTURE.exists() and json.loads(FIXTURE.read_text(encoding="utf-8")) != fixture:
        raise AssertionError("unexpected C68 projection input")
    lifts = counts(7, edges, original)
    jumps = check(7, edges, lifts)
    histogram = Counter(lifts)
    if histogram != {0: 240, 32: 3, 64: 7, 128: 5, 256: 1}:
        raise AssertionError(("C68 multiplicities", histogram))
    inferred = [(u, v, w, "?") for (u, v), w in zip(edges, jumps, strict=True)]
    if solve(**fixture)["lifts"] != 1440 or solve(7, inferred)["lifts"] != 1440:
        raise AssertionError("unexpected C68 wildcard total")
    return {
        "inferred_jumps": jumps,
        "words": len(lifts),
        "feasible": len(lifts) - histogram[0],
        "lifts": sum(lifts),
        "words_by_lift_count": dict(sorted(histogram.items())),
        "deleted_paths": deleted_paths(edges, original, lifts),
    }


def exhaustive_tiny() -> dict:
    """Classify all 256 Boolean tables on each of two three-edge graphs."""
    # In a triangle, a pair of E edges closes iff their weights agree. All E
    # closes iff one weight is the sum of the other two. Either choice of
    # all-E status is possible with zero or one equal pair, never with three.
    triangle = {}
    for pairs in ((), (3,), (5,), (6,), (3, 5, 6)):
        for full in (False, True):
            if full and len(pairs) == 3:
                continue
            support = (0, *pairs, 7) if full else (0, *pairs)
            triangle[support] = [8 if a == 0 else 2 if a == 7 else 4 for a in support]
    # On parallel edges, any Z forces every edge Z. All E requires equal jumps.
    parallel = {(0,): [8], (0, 7): [8, 2]}
    summary = {}
    for name, n, edges, allowed in (
        ("triangle", 3, [(0, 1), (1, 2), (2, 0)], triangle),
        ("parallel", 2, [(0, 1), (1, 0), (0, 1)], parallel),
    ):
        for bits in range(256):
            table = [bool(bits & (1 << a)) for a in range(8)]
            support = tuple(a for a in range(8) if table[a])
            if support in allowed:
                expected = [0] * 8
                for a, value in zip(support, allowed[support], strict=True):
                    expected[a] = value
                check(n, edges, expected)
            elif realize(n, edges.copy(), table) is not None:
                raise AssertionError(("accepted impossible table", name, support))
        summary[name] = {"tables": 256, "realizable": len(allowed)}
    return summary


def topology_obstruction() -> dict:
    """Two simple bridgeless graphs with the same degree sequence."""
    # Lengths 1,2,4. Edges 0 and 1 can cancel along one complete path.
    first = [(0, 2), (2, 1), (0, 1), (0, 3), (3, 4), (4, 5), (5, 1)]
    # Lengths 1,3,3. The direct Z path pins the shared depth to zero.
    # A single E on each long path cannot achieve that depth.
    second = [(0, 2), (3, 1), (0, 1), (2, 4), (4, 1), (0, 5), (5, 3)]
    lifts = counts(6, first, [1, 1, 4, 8, 16, 32, 64])
    if {a: k for a, k in enumerate(lifts) if k} != {0: 128, 3: 64}:
        raise AssertionError("unexpected two-edge cancellation")
    check(6, first, lifts)
    if realize(6, second, list(map(bool, lifts))) is not None:
        raise AssertionError("accepted a forbidden support on the second graph")
    return {
        "supports": [0, 3],
        "accepted_lengths": [1, 2, 4],
        "rejected_lengths": [1, 3, 3],
    }


def graph_replays() -> dict:
    seed = 20261215
    rng = Random(seed)
    examples = [
        (0, [], []),
        (3, [], []),
        (4, [(0, 0), (1, 2), (2, 1)], [3, 5, 5]),
        (4, [(0, 1), (1, 2), (2, 3), (3, 0)], [1, 1, 1, 1]),
        (6, [(i, (i + 1) % 6) for i in range(6)], [85, 43, 1, 4, 16, 64]),
    ]
    for i in range(24):
        n = rng.randint(1, 6)
        edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(3 + i % 4)]
        examples.append((n, edges, [rng.randint(1, 4) for _ in edges]))
    words = 0
    for n, edges, original in examples:
        lifts = counts(n, edges, original)
        check(n, edges, lifts)
        words += len(lifts)
    return {"seed": seed, "multigraphs": len(examples), "words": words}


def exhaustive_four() -> dict:
    """Compare the complete decision procedure with an independent bounded grid."""

    def table(w) -> int:
        a, b, c, d = w
        mask = 0
        for x, y, z, t in product((-1, 0, 1), repeat=4):
            if a * x + b * y + c * z + d * t == 0:
                mask |= 1 << (abs(x) + 2 * abs(y) + 4 * abs(z) + 8 * abs(t))
        return mask

    grid = {table(w) for w in product(range(9), repeat=4)}
    accepted = set()
    for bits in range(1 << 16):
        row = equation([bool(bits & (1 << a)) for a in range(16)])
        if row is not None:
            if (
                len(row) != 4
                or any(type(c) is not int or c < 0 for c in row)
                or table(row) != bits
            ):
                raise AssertionError(("wrong equation", bits, row))
            accepted.add(bits)
    positive = sum(all(not bits & (1 << j) for j in (1, 2, 4, 8)) for bits in accepted)
    if accepted != grid or (len(accepted), positive) != (157, 104):
        raise AssertionError((accepted ^ grid, len(accepted), positive))
    return {
        "tables": 1 << 16,
        "realizable": len(accepted),
        "positive": positive,
        "grid_equations": 9**4,
    }


def main() -> None:
    report = {
        "fixture": fixture_replay(),
        "exhaustive": exhaustive_tiny(),
        "four_sites": exhaustive_four(),
        "topology": topology_obstruction(),
        "graphs": graph_replays(),
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
