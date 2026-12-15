"""Exact global exchange tolerance on two labelled coordinate frames.

With --input read JSON containing first and second (integer xyz rows), swaps
(disjoint label pairs in the second frame), pairs (arbitrary measured label
pairs), and optional positive integer scale (coordinate denominator, default
1). Labels and swap indices start at zero. All other labels stay fixed. The
empty set of measurements costs zero. Without --input use the coordinates
printed by ring_exchange_audit.py --xyz to ten decimal places. Exactness is
for these decimal frames, independent of any molecular interpretation.
Default radii 2 through 8 plus 38 (all pairs) suffice by monotonicity.
A final control checks which masks attain both optima at every radius.
The exact forced labels in this control may depend on coordinate rounding.

Both metrics are minimized independently. The reported pair [a,b] of squared
integer distances gives |sqrt(a)-sqrt(b)|/scale for length, |a-b|/scale² for
squared. Mask character i is the bit of swap i. A proof step [u,v,i,j] is
an implication from literal u to literal v forced by pair (i,j) at every
smaller tolerance. Literal 2*s+b asserts swap s has bit b. Use --verify
REPORT with the original input to check certificates without optimizing.

Threshold feasibility is 2-SAT. At most four valuations per pair suffice.
Sorting weights and binary searching with iterative SCC passes takes
O((swaps + pairs) log(2 + pairs)) arithmetic operations in the graph stage.
Reading and relabelling the frames also takes linear time in the label count.
"""

import argparse
import json
from collections import deque
from collections.abc import Iterator
from dataclasses import dataclass
from functools import cmp_to_key
from hashlib import sha256
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from random import Random
from typing import Any, Literal, TypeAlias

if __package__:
    from . import ring_exchange_audit as exchange
    from .ring_resolution_audit import compare_gaps
else:
    import ring_exchange_audit as exchange
    from ring_resolution_audit import compare_gaps

Point: TypeAlias = tuple[int, int, int]
Pair: TypeAlias = tuple[int, int]
Graph: TypeAlias = list[list[int]]
Report: TypeAlias = dict[str, Any]
Metric: TypeAlias = Literal["length", "squared"]
METRICS: tuple[Metric, ...] = ("length", "squared")
TICKS = 10**12


def check(ok: bool, message: str) -> None:
    if not ok:
        raise ValueError(message)


@dataclass
class Problem:
    first: list[Point]
    second: list[Point]
    swaps: list[Pair]
    pairs: list[Pair]
    scale: int = 1

    def __post_init__(self) -> None:
        n = len(self.first)
        check(len(self.second) == n, "frame sizes differ")
        check(
            type(self.scale) is int and self.scale > 0,
            "expected positive integer scale",
        )
        for block, width in (
            (self.first, 3),
            (self.second, 3),
            (self.swaps, 2),
            (self.pairs, 2),
        ):
            check(isinstance(block, list), "expected an array of rows")
            for row in block:
                check(
                    isinstance(row, (tuple, list))
                    and len(row) == width
                    and all(type(t) is int for t in row),
                    "expected integer rows of the correct width",
                )
                if width == 2:
                    check(all(0 <= t < n for t in row), "label out of range")
        self.swaps = [(a, b) for a, b in self.swaps]
        self.pairs = [(a, b) for a, b in self.pairs]
        check(
            len({i for pair in self.swaps for i in pair}) == 2 * len(self.swaps),
            "swaps must be disjoint transpositions",
        )

    def digest(self) -> str:
        return sha256(
            json.dumps(vars(self), sort_keys=True, separators=(",", ":")).encode()
        ).hexdigest()


def compare(metric: Metric, x: Pair, y: Pair) -> int:
    if metric == "length":
        return compare_gaps(x, y)
    a, b = x
    c, d = y
    delta = abs(a - b) - abs(c - d)
    return (delta > 0) - (delta < 0)


def floor_ticks(metric: Metric, gap: Pair, scale: int) -> int:
    a, b = gap
    if metric == "squared":
        return abs(a - b) * TICKS // (scale * scale)
    # The absolute difference of floors misses by strictly less than one
    # tick before division. Only a downward correction can be needed.
    x, y = a * TICKS * TICKS, b * TICKS * TICKS
    q = abs(isqrt(x) - isqrt(y)) // scale
    return q - int(compare_gaps((x, y), ((q * scale) ** 2, 0)) < 0)


def squared(a: Point, b: Point) -> int:
    return sum((x - y) ** 2 for x, y in zip(a, b, strict=True))


def assignment_cost(p: Problem, metric: Metric, mask: str) -> Pair:
    order = list(range(len(p.first)))
    for bit, (i, j) in zip(mask, p.swaps, strict=True):
        if bit == "1":
            order[i], order[j] = j, i
    worst = (0, 0)
    for i, j in p.pairs:
        d = (
            squared(p.first[i], p.first[j]),
            squared(p.second[order[i]], p.second[order[j]]),
        )
        if compare(metric, d, worst) > 0:
            worst = d
    return worst


@dataclass(frozen=True)
class Entry:
    pair: Pair
    gap: Pair


Arcs: TypeAlias = dict[Pair, Entry]


def implications(p: Problem, metric: Metric) -> tuple[Entry | None, Arcs]:
    owner = {i: k for k, pair in enumerate(p.swaps) for i in pair}
    other = {i: a + b - i for a, b in p.swaps for i in (a, b)}
    floor = None
    arcs: Arcs = {}
    for i, j in p.pairs:
        d = squared(p.first[i], p.first[j])
        # If both ends belong to the same exchange, the pair is invariant.
        ids = (
            []
            if owner.get(i) == owner.get(j)
            else sorted({owner[t] for t in (i, j) if t in owner})
        )
        for bits in product((0, 1), repeat=len(ids)):
            chosen = {k for k, b in zip(ids, bits, strict=True) if b}
            a, b = (other[t] if owner.get(t) in chosen else t for t in (i, j))
            entry = Entry((i, j), (d, squared(p.second[a], p.second[b])))
            if not ids:
                if floor is None or compare(metric, entry.gap, floor.gap) > 0:
                    floor = entry
                continue
            # A unary prohibition produces its own contrapositive.
            u = 2 * ids[0] + bits[0]
            v = 2 * ids[-1] + bits[-1]
            for edge in ((u, v ^ 1), (v, u ^ 1)):
                if edge not in arcs or compare(metric, entry.gap, arcs[edge].gap) > 0:
                    arcs[edge] = entry
    return floor, arcs


def components(g: Graph) -> list[int]:
    """Iterative Kosaraju. IDs increase along edges between components."""
    reverse: Graph = [[] for _ in g]
    for u, vs in enumerate(g):
        for v in vs:
            reverse[v].append(u)
    order: list[int] = []
    seen = set()
    for root in range(len(g)):
        stack = [root]
        while stack:
            u = stack.pop()
            if u < 0:
                order.append(~u)
            elif u not in seen:
                seen.add(u)
                stack.append(~u)
                stack.extend(g[u])
    ids = [-1] * len(g)
    for label, root in enumerate(reversed(order)):
        if ids[root] >= 0:
            continue
        stack = [root]
        while stack:
            u = stack.pop()
            if ids[u] < 0:
                ids[u] = label
                stack.extend(reverse[u])
    return ids


def path(g: Graph, arcs: Arcs, start: int) -> list[list[int]]:
    pred = {start: start}
    q = deque([start])
    while q:
        u = q.popleft()
        for v in g[u]:
            if v not in pred:
                pred[v] = u
                q.append(v)
    end = start ^ 1
    out = []
    while end != start:
        u = pred[end]
        out.append([u, end, *arcs[u, end].pair])
        end = u
    return out[::-1]


def solve(p: Problem, metric: Metric) -> Report:
    floor, arcs = implications(p, metric)
    bottom = (0, 0) if floor is None else floor.gap
    weights = [a.gap for a in arcs.values() if compare(metric, a.gap, bottom) > 0]
    weights.sort(key=cmp_to_key(lambda a, b: compare(metric, a, b)))
    weights.insert(0, bottom)

    def threshold(
        gap: Pair, include_equal: bool
    ) -> tuple[Graph, list[int], int | None]:
        g: Graph = [[] for _ in range(2 * len(p.swaps))]
        for (u, v), entry in arcs.items():
            if compare(metric, entry.gap, gap) >= (0 if include_equal else 1):
                g[u].append(v)
        ids = components(g)
        bad = next((u for u in range(0, len(g), 2) if ids[u] == ids[u + 1]), None)
        return g, ids, bad

    lo, hi = 0, len(weights) - 1
    while lo < hi:
        mid = (lo + hi) // 2
        if threshold(weights[mid], False)[2] is None:
            hi = mid
        else:
            lo = mid + 1
    optimum = weights[lo]
    _, ids, bad = threshold(optimum, False)
    check(bad is None, "infeasible computed optimum")
    mask = "".join("1" if ids[u] < ids[u + 1] else "0" for u in range(0, len(ids), 2))
    lower: Report = {}
    if compare(metric, optimum, (0, 0)) > 0:
        if lo == 0 and floor is not None:
            lower["fixed"] = list(floor.pair)
        else:
            g, _, bad = threshold(optimum, True)
            if bad is None:
                raise ValueError("missing strict lower bound")
            lower["paths"] = [path(g, arcs, bad), path(g, arcs, bad ^ 1)]
    attained = assignment_cost(p, metric, mask)
    check(compare(metric, optimum, attained) == 0, "inconsistent exchange assignment")
    return {
        "mask": mask,
        "squared_integers": list(attained),
        "floor_ticks": floor_ticks(metric, attained, p.scale),
        "lower": lower,
    }


def verify(p: Problem, metric: Metric, cert: Report) -> None:
    """Check one attaining permutation and its matching lower bound.

    This routine neither constructs the implication graph nor searches.
    Only the listed forced valuations need to be checked for the lower bound.
    """
    mask = cert["mask"]
    check(
        isinstance(mask, str) and len(mask) == len(p.swaps) and set(mask) <= set("01"),
        "bad mask",
    )
    gap = assignment_cost(p, metric, mask)
    reported = cert["squared_integers"]
    check(
        reported == list(gap) and all(type(x) is int for x in reported),
        "incorrect witness cost",
    )
    check(
        type(cert["floor_ticks"]) is int
        and cert["floor_ticks"] == floor_ticks(metric, gap, p.scale),
        "incorrect floor",
    )
    lower = cert["lower"]
    if compare(metric, gap, (0, 0)) == 0:
        check(lower == {}, "expected trivial zero bound")
        return
    check(
        isinstance(lower, dict) and set(lower) in ({"fixed"}, {"paths"}),
        "expected exactly one lower-bound proof",
    )
    pairs = set(p.pairs)
    owner = {i: k for k, pair in enumerate(p.swaps) for i in pair}

    def check_pair(i: int, j: int, force: dict[int, int]) -> None:
        check(type(i) is int and type(j) is int and (i, j) in pairs, "unmeasured pair")
        if force:
            check(
                {owner[a] for a in (i, j) if a in owner} == set(force),
                "unsupported implication",
            )
        else:
            check(owner.get(i) == owner.get(j), "not an invariant pair")

        def apply(a: int) -> int:
            if a not in owner or not force.get(owner[a], 0):
                return a
            u, v = p.swaps[owner[a]]
            return u if a == v else v

        cost = (
            squared(p.first[i], p.first[j]),
            squared(p.second[apply(i)], p.second[apply(j)]),
        )
        check(compare(metric, cost, gap) >= 0, "edge too weak")

    if "fixed" in lower:
        i, j = lower["fixed"]
        check_pair(i, j, {})
        return
    forward, backward = lower["paths"]
    start = forward[0][0]
    for steps, root in ((forward, start), (backward, start ^ 1)):
        u = root
        for x, y, i, j in steps:
            check(
                type(x) is int
                and type(y) is int
                and x == u
                and x != y
                and 0 <= x < 2 * len(mask)
                and 0 <= y < 2 * len(mask),
                "invalid literal path",
            )
            check_pair(i, j, {x // 2: x % 2, y // 2: 1 - y % 2})
            u = y
        check(u == (root ^ 1), "path fails to reach complement")


def cases(source: Path | None) -> Iterator[tuple[str, Problem]]:
    if source:
        yield "input", Problem(**json.loads(source.read_bytes()))
        return

    def decimal_frame(frame: exchange.Pose) -> list[Point]:
        def fixed(v: float) -> int:
            return int(f"{v:.10f}".replace(".", ""))

        return [(fixed(x), fixed(y), fixed(z)) for x, y, z in frame]

    first, second = map(decimal_frame, exchange.frames())
    swaps = [(i, i + 1) for i in range(exchange.N, len(first), 2)]
    for radius in (2, 3, 4, 5, 6, 7, 8, 38):
        pairs = [
            p for p in combinations(range(len(first)), 2) if exchange.hops(*p) <= radius
        ]
        yield f"radius_{radius}", Problem(first, second, swaps, pairs, 10**10)


def simultaneous(problems: dict[str, Problem], results: Report) -> Report:
    """Fixture-only check. Force bits by unit propagation at one optimum.

    Check both extensions of the sole remaining bit against every
    separately certified optimum. This is not a general counting routine.
    """
    for metric in METRICS:
        start = results["radius_8"][metric]["squared_integers"]
        end = results["radius_38"][metric]["squared_integers"]
        check(compare(metric, start, end) == 0, "endpoints do not certify a plateau")
    p = problems["radius_4"]
    gap = results["radius_4"]["length"]["squared_integers"]
    _, arcs = implications(p, "length")
    g: Graph = [[] for _ in range(2 * len(p.swaps))]
    forced: set[int] = set()
    for (u, v), entry in arcs.items():
        if compare_gaps(entry.gap, gap) > 0:
            g[u].append(v)
            if u == (v ^ 1):
                forced.add(v)
    units = len(forced)
    todo = list(forced)
    while todo:
        for v in g[todo.pop()]:
            if v not in forced:
                forced.add(v)
                todo.append(v)
    check(all((v ^ 1) not in forced for v in forced), "inconsistent unit consequences")
    free = set(range(len(p.swaps))) - {u // 2 for u in forced}
    check(len(free) == 1, "expected one unresolved swap")
    extra = free.pop()
    masks = []
    for bit in (0, 1):
        mask = "".join(
            str(bit if j == extra else int(2 * j + 1 in forced))
            for j in range(len(p.swaps))
        )
        for name, case in problems.items():
            for metric in METRICS:
                target = results[name][metric]["squared_integers"]
                check(
                    compare(metric, assignment_cost(case, metric, mask), target) == 0,
                    "not jointly optimal",
                )
        masks.append(mask)
    return {
        "radius_4_length_units": units,
        "radius_4_length_forced": len(forced),
        "free_swap": extra,
        "masks_for_both_metrics_radii_2_to_38": masks,
    }


def run(source: Path | None, stored: Report | None) -> Report:
    result: Report = {"ticks_per_unit": TICKS, "cases": {}}
    problems = dict(cases(source))
    for name, p in problems.items():
        row: Report = {
            "input_sha256": p.digest(),
            "labels": len(p.first),
            "swaps": len(p.swaps),
            "pairs": len(p.pairs),
            "scale": p.scale,
        }
        for metric in METRICS:
            cert = solve(p, metric) if stored is None else stored["cases"][name][metric]
            verify(p, metric, cert)
            row[metric] = cert
        result["cases"][name] = row
    if source is None:
        result["simultaneous"] = simultaneous(problems, result["cases"])
    if stored is not None:
        check(result == stored, "report metadata mismatch")
    return result


def self_test() -> Report:
    """Exhaustive permutation comparison on reproducible small instances."""
    rng = Random(12791)
    trials = 0
    for _ in range(240):
        n = rng.randrange(1, 15)
        labels = rng.sample(range(n), n)
        swaps = list(zip(labels[::2], labels[1::2]))[: rng.randrange(n // 2 + 1)]

        def point() -> Point:
            return rng.randint(-5, 5), rng.randint(-5, 5), rng.randint(-5, 5)

        a = [point() for _ in labels]
        b = [point() for _ in labels]
        pairs = [
            (rng.randrange(n), rng.randrange(n)) for _ in range(rng.randrange(3 * n))
        ]
        p = Problem(a, b, swaps, pairs, rng.randint(1, 13))
        for metric in METRICS:
            cert = solve(p, metric)
            verify(p, metric, cert)
            optimum = assignment_cost(p, metric, cert["mask"])
            for bits in product("01", repeat=len(swaps)):
                cost = assignment_cost(p, metric, "".join(bits))
                check(compare(metric, optimum, cost) <= 0, "better assignment found")
            trials += 1
    return {"seed": 12791, "exhaustive_metric_trials": trials}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path)
    parser.add_argument("--verify", type=Path)
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.self_test and (args.input or args.verify):
        parser.error("use --self-test separately")
    try:
        if args.self_test:
            result = self_test()
        elif args.verify:
            stored = json.loads(args.verify.read_bytes())
            check(isinstance(stored, dict), "expected report")
            run(args.input, stored)
            result = {"verified": True}
        else:
            result = run(args.input, None)
        output = json.dumps(result, indent=2)
    except (OSError, ValueError, TypeError, KeyError, IndexError) as exc:
        parser.error(str(exc))
    print(output)


if __name__ == "__main__":
    main()
