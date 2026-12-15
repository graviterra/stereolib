"""Individual edge lengths on fused, bridged, spiro and disconnected graphs.

A JSON request has "n" labels 0..n-1 and "edges" [i,j,length], [i,j,lo,hi]
or [i,j,lo,hi,open_lo,open_hi]. Lengths are rational numbers or strings.
Every edge is drawn. Sites must be distinct, incident bonds noncollinear
and nonincident segments disjoint. A parallel entry restricts the same edge.
There are no assigned valence angles, atomic radii, hands or energies.

Decisions and triangle certificates are exact. A residual core is not a
rejection. --coordinates optionally constructs a separate floating witness.
--sugars brackets the uniform relative error thresholds of saved frameworks.
--critical takes fixed positive lengths and gives the signed cycle threshold.
--counterexample extracts a K4 model and checks its diagonal obstruction.
"""

from __future__ import annotations

import argparse
import json
import math
from collections import deque
from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction as F
from heapq import heappop, heappush
from itertools import combinations
from pathlib import Path
from random import Random
from typing import Any

Pair = tuple[int, int]
Point = tuple[float, float, float]
ZERO = F(0)


def require(test: bool, why: str) -> None:
    if not test:
        raise ValueError(why)


def pair(i: int, j: int) -> Pair:
    return (i, j) if i < j else (j, i)


@dataclass(frozen=True)
class Window:
    lo: F
    hi: F
    open_lo: bool = False
    open_hi: bool = False

    def __post_init__(self) -> None:
        for k in ("lo", "hi"):
            value = getattr(self, k)
            if type(value) is not F:
                object.__setattr__(self, k, rational(value))
        require(
            type(self.open_lo) is bool and type(self.open_hi) is bool,
            "expected Boolean endpoint flags",
        )

    def contains(self, x: F) -> bool:
        return (
            x > 0
            and (x > self.lo or x == self.lo and not self.open_lo)
            and (x < self.hi or x == self.hi and not self.open_hi)
        )

    def valid(self) -> bool:
        return self.hi > max(ZERO, self.lo) or self.contains(self.lo)

    def sample(self) -> F:
        x = (max(ZERO, self.lo) + self.hi) / 2
        require(self.contains(x), "empty interval during reverse substitution")
        return x

    def meet(self, other: Window) -> Window:
        lo, hi = max(self.lo, other.lo), min(self.hi, other.hi)
        return Window(
            lo,
            hi,
            any(w.lo == lo and w.open_lo for w in (self, other)),
            any(w.hi == hi and w.open_hi for w in (self, other)),
        )

    def series(self, other: Window) -> Window:
        return Window(
            max(ZERO, self.lo - other.hi, other.lo - self.hi),
            self.hi + other.hi,
            True,
            True,
        )

    def sides(self, other: Window, d: F) -> tuple[F, F]:
        """Exact inverse of a strict triangle projection at fixed base d."""
        u = self.meet(
            Window(max(d - other.hi, other.lo - d), d + other.hi, True, True)
        ).sample()
        v = other.meet(Window(abs(d - u), d + u, True, True)).sample()
        require(abs(u - v) < d < u + v, "degenerate inverse triangle")
        return u, v


Graph = dict[Pair, Window]
Lengths = dict[Pair, F]


def fixed(x: int | F) -> Window:
    return Window(F(x), F(x))


def rational(x: Any) -> F:
    require(type(x) in (int, str, F), "expected rational length")
    return F(x)


def parse(data: dict[str, Any]) -> tuple[int, Graph]:
    require(
        isinstance(data, dict) and isinstance(data.get("edges"), list),
        "expected n and edges",
    )
    n = data.get("n")
    if type(n) is not int or n < 0:
        raise ValueError("invalid vertex count")
    out: Graph = {}
    for e in data["edges"]:
        require(isinstance(e, list) and len(e) in (3, 4, 6), "malformed edge")
        i, j = e[:2]
        require(
            all(type(x) is int and 0 <= x < n for x in (i, j)), "vertex out of range"
        )
        w = (
            fixed(rational(e[2]))
            if len(e) == 3
            else Window(rational(e[2]), rational(e[3]), *e[4:])
        )
        key = pair(i, j)
        out[key] = out[key].meet(w) if key in out else w
    return n, out


@dataclass(frozen=True)
class Step:
    vertex: int
    neighbors: tuple[int, ...]
    windows: tuple[Window, ...]


@dataclass
class Decision:
    status: str
    trace: list[Step]
    core: Graph
    obstruction: Pair | None = None

    def lengths(self) -> Lengths:
        """Rational lengths for all original edges and the virtual fill edges."""
        require(self.status == "feasible", "no complete elimination order")
        out: Lengths = {}
        for step in reversed(self.trace):
            x, nb, w = step.vertex, step.neighbors, step.windows
            if len(nb) == 1:
                out[pair(x, nb[0])] = w[0].sample()
            elif len(nb) == 2:
                a, b = nb
                da, db = w[0].sides(w[1], out[a, b])
                out[pair(x, a)], out[pair(x, b)] = da, db
        return out


def peel(n: int, edges: Graph) -> Decision:
    """Suppress degree-two sites and propagate strict length windows."""
    require(type(n) is int and n >= 0, "invalid vertex count")
    graph = edges.copy()
    adj: list[set[int]] = [set() for _ in range(n)]
    for (i, j), w in graph.items():
        require(0 <= i <= j < n, "expected ordered endpoints")
        if i == j or not w.valid():
            return Decision("infeasible", [], graph, (i, j))
        adj[i].add(j)
        adj[j].add(i)
    todo = deque(i for i in range(n) if len(adj[i]) <= 2)
    seen = set(todo)
    trace = []
    while todo:
        i = todo.popleft()
        nb = tuple(sorted(adj[i]))
        w = tuple(graph.pop(pair(i, j)) for j in nb)
        trace.append(Step(i, nb, w))
        for j in nb:
            adj[j].remove(i)
        if len(nb) == 2:
            a, b = nb
            fill = w[0].series(w[1])
            if (a, b) in graph:
                fill = graph[a, b].meet(fill)
            graph[a, b] = fill
            if not fill.valid():
                return Decision("infeasible", trace, graph, (a, b))
            adj[a].add(b)
            adj[b].add(a)
        for j in nb:
            if j not in seen and len(adj[j]) <= 2:
                todo.append(j)
                seen.add(j)
    return Decision("core" if graph else "feasible", trace, graph)


def critical(edges: Graph, *, adverse: bool = False) -> tuple[F, Pair | None]:
    """Largest (edge_lower - detour_upper)/(edge_lower + detour_upper).

    Uses positive windows after parallel intersection. An edge with zero
    effective lower endpoint and an edge with no detour both score -1.
    For strictly positive lower bounds adverse=True swaps the roles of
    the endpoints to bound the worst case over all assignments.
    """
    adj: dict[int, list[tuple[int, F]]] = {}
    for (a, b), w in edges.items():
        require(a < b and w.valid(), "cycle test needs valid edges")
        weight = w.lo if adverse else w.hi
        require(weight > 0, "shortest paths require positive weights")
        adj.setdefault(a, []).append((b, weight))
        adj.setdefault(b, []).append((a, weight))
    best, worst = F(-1), None
    for (a, b), w in sorted(edges.items()):
        bound = w.hi if adverse else w.lo
        if bound <= 0:
            continue
        queue = [(ZERO, a)]
        done = set()
        while queue:
            length, x = heappop(queue)
            if x in done:
                continue
            done.add(x)
            if x == b:
                score = (bound - length) / (bound + length)
                if score > best:
                    best, worst = score, (a, b)
                break
            for y, hi in adj[x]:
                if y not in done and (x, y) != (a, b):
                    heappush(queue, (length + hi, y))
    return best, worst


def threshold(n: int, edges: Graph) -> dict[str, Any]:
    """For closed relative error boxes 0 <= t < 1, report the strict cutoffs.

    Some point in the box passes every cycle iff t > score. Every point
    passes iff t < -score. The spatial interpretations of these two
    statements require the graph to be peelable irrespective of lengths.
    """
    require(
        all(w.valid() and w.lo == w.hi for w in edges.values()),
        "--critical requires positive singleton windows",
    )
    score, e = critical(edges)
    peelable = peel(n, {k: fixed(1) for k in edges}).status == "feasible"
    return {
        "scope": "spatial" if peelable else "strict cycle inequalities only",
        "critical_edge": e,
        "some_assignment_iff_t_greater_than": str(score),
        "every_assignment_iff_t_less_than": str(-score),
        "relative_error_domain": "0 <= t < 1",
    }


def minor(n: int, edges: Iterable[Pair]) -> list[list[int]]:
    """Extract and verify four connected branch sets for a nonpeelable graph.

    Edge-minimal graphs containing a K4 minor are subdivisions of K4.
    Perform this slower diagnostic only for small cores on request.
    """
    graph = {e: fixed(1) for e in sorted(edges)}
    require(peel(n, graph).status == "core", "no obstructing core")
    for e in list(graph):
        old = graph.pop(e)
        if peel(n, graph).status != "core":
            graph[e] = old
    adj = [set() for _ in range(n)]
    for a, b in graph:
        adj[a].add(b)
        adj[b].add(a)
    roots = [i for i, row in enumerate(adj) if len(row) == 3]
    require(
        len(roots) == 4 and all(len(row) in (0, 2, 3) for row in adj),
        "invalid subdivision",
    )
    groups = []
    for a in roots:
        group = [a]
        for b in sorted(adj[a]):
            x, y = a, b
            path = []
            while len(adj[y]) == 2:
                path.append(y)
                (z,) = adj[y] - {x}
                x, y = y, z
            if a < y:
                group += path
        groups.append(sorted(group))
    require(sum(map(len, groups)) == len(set().union(*groups)), "overlapping branches")
    for g in groups:
        reached = {g[0]}
        stack = [g[0]]
        while stack:
            for x in (adj[stack.pop()] & set(g)) - reached:
                reached.add(x)
                stack.append(x)
        require(len(reached) == len(g), "disconnected branch")
    for g, h in combinations(groups, 2):
        require(any(adj[i] & set(h) for i in g), "missing cross edge")
    return groups


def obstruct(n: int, edges: Iterable[Pair], groups: list[list[int]]) -> Graph:
    """Strict metric on a K4 model with impossible Euclidean diagonals."""
    color = {x: i for i, g in enumerate(groups) for x in g}
    lengths = [F(1, 100 * n), F(1), F(3, 2), F(1)]
    return {
        (a, b): fixed(lengths[(color.get(a, 0) - color.get(b, 0)) % 4])
        for a, b in edges
    }


def diagonals(edges: Graph, groups: list[list[int]]) -> dict[str, Any] | None:
    """Bound the six representative distances by tree paths within branches.

    The diagonal-square sum of a Euclidean quadrilateral cannot exceed
    its side-square sum. Subtracting gives four times the squared distance
    between the diagonal midpoints.
    """
    color = {x: i for i, g in enumerate(groups) for x in g}
    within: dict[int, list[tuple[int, F]]] = {}
    for (x, y), w in edges.items():
        if x in color and color[x] == color.get(y):
            within.setdefault(x, []).append((y, w.hi))
            within.setdefault(y, []).append((x, w.hi))
    dist = {g[0]: ZERO for g in groups}
    stack = list(dist)
    while stack:
        x = stack.pop()
        for y, d in within.get(x, []):
            if y not in dist:
                dist[y] = dist[x] + d
                stack.append(y)
    bounds: dict[Pair, tuple[F, F]] = {}
    for (x, y), w in edges.items():
        if x not in color or y not in color or color[x] == color[y]:
            continue
        key = pair(color[x], color[y])
        spread = dist[x] + dist[y]
        lo, hi = bounds.get(key, (ZERO, w.hi + spread))
        bounds[key] = max(lo, w.lo - spread), min(hi, w.hi + spread)
    for i in (1, 2, 3):
        opposite = {(0, i), tuple(j for j in (1, 2, 3) if i != j)}
        lower = sum((lo**2 for e, (lo, _) in bounds.items() if e in opposite), ZERO)
        upper = sum((hi**2 for e, (_, hi) in bounds.items() if e not in opposite), ZERO)
        if lower > upper:
            return {
                "representatives": [g[0] for g in groups],
                "opposite": sorted(opposite),
                "diagonal_squares_at_least": str(lower),
                "side_squares_at_most": str(upper),
            }
    return None


def sub(a: Point, b: Point) -> Point:
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def dot(a: Point, b: Point) -> float:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a: Point, b: Point) -> Point:
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def unit(v: Point) -> Point:
    return scale(1 / math.hypot(*v), v)


def scale(f: float, v: Point) -> Point:
    return f * v[0], f * v[1], f * v[2]


def spatial(decision: Decision, lengths: Lengths) -> dict[str, Any]:
    """Numerical illustration. A failed floating replay never implies infeasibility."""
    rng = Random(71373)
    xyz: dict[int, Point] = {}
    bonds: list[tuple[int, int, Point]] = []
    tol = 1e-9
    for step in reversed(decision.trace):
        x = step.vertex
        nb = step.neighbors
        origin: Point = (0.0, 0.0, 0.0)
        radius = 1.0
        axis: Point = (0.0, 0.0, 1.0)
        if nb:
            origin = xyz[nb[0]]
            radius = float(lengths[pair(x, nb[0])])
        if len(nb) == 2:
            a, b = nb
            d = float(lengths[a, b])
            s = float(lengths[pair(x, b)])
            axis = unit(sub(xyz[b], xyz[a]))
            t = (radius * radius - s * s + d * d) / (2 * d)
            origin = sub(origin, scale(-t, axis))
            radius = math.sqrt(max(0.0, (radius - t) * (radius + t)))
            require(radius > 0, "lost numerical triangle height")
        for _ in range(128):
            q = (rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0), rng.gauss(0.0, 1.0))
            if len(nb) == 2:
                q = cross(axis, q)
            pos = sub(origin, scale(-radius, unit(q)))
            if min((math.dist(y, pos) for y in xyz.values()), default=1.0) < tol:
                continue
            dirs = {j: unit(sub(pos, p)) for j, p in xyz.items()}
            if any(
                math.hypot(*cross(i, j)) < tol
                for i, j in combinations(dirs.values(), 2)
            ):
                continue
            if any(
                abs(dot(dirs[j], d)) < tol or abs(dot(cross(dirs[j], d), dirs[u])) < tol
                for j in nb
                for u, v, d in bonds
                if j not in (u, v)
            ):
                continue
            xyz[x] = pos
            bonds.extend((x, j, dirs[j]) for j in nb)
            break
        else:
            raise ArithmeticError("no well-separated floating candidate")
    err = max(
        (
            abs(math.dist(xyz[i], xyz[j]) / float(d) - 1)
            for (i, j), d in lengths.items()
        ),
        default=0.0,
    )
    require(err < tol, "relative length error too large")
    return {"max_relative_error": err, "xyz": [xyz[i] for i in range(len(xyz))]}


def rows(edges: Graph) -> list[list[Any]]:
    return [
        [a, b, str(w.lo), str(w.hi), w.open_lo, w.open_hi]
        for (a, b), w in sorted(edges.items())
    ]


def analyze(
    n: int, edges: Graph, coordinates: bool = False, counterexample: bool = False
) -> dict[str, Any]:
    answer = peel(n, edges)
    result: dict[str, Any] = {"status": answer.status, "eliminated": len(answer.trace)}
    if answer.status == "infeasible":
        result["empty_edge_or_loop"] = answer.obstruction
        return result
    if answer.status == "core":
        result["residual_windows"] = rows(answer.core)
        score, e = critical(answer.core)
        if score >= 0:
            result.update(status="infeasible", failing_core_edge=e)
        if counterexample:
            groups = minor(n, edges)
            proof = diagonals(edges, groups)
            result["branches"] = groups
            if proof:
                result.update(status="infeasible", quadrilateral=proof)
            other = obstruct(n, edges, groups)
            require(critical(other)[0] < 0, "strict metric check")
            conflict = diagonals(other, groups)
            require(conflict is not None, "synthetic diagonal obstruction")
            result["synthetic_infeasible_assignment"] = {
                "edges": rows(other),
                "quadrilateral": conflict,
            }
        return result
    lengths = answer.lengths()
    require(all(w.contains(lengths[e]) for e, w in edges.items()), "input length lost")
    result["steps"] = [[s.vertex, *s.neighbors] for s in answer.trace]
    result["lengths_with_fill"] = [
        [a, b, str(d)] for (a, b), d in sorted(lengths.items())
    ]
    if coordinates:
        try:
            result["floating"] = spatial(answer, lengths)
        except (ArithmeticError, ValueError) as exc:
            result["floating_failure"] = str(exc)
    return result


def fixtures() -> list[dict[str, Any]]:
    examples = []
    for name, cycles in [
        ("fused", [[0, 1, 2, 3, 4, 5], [4, 5, 6, 7, 8, 9]]),
        ("bridged", [[0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 6]]),
        ("spiro", [[0, 1, 2, 3, 4], [0, 5, 6, 7, 8, 9]]),
        ("tetrahedron", [[0, 1, 2], [0, 1, 3], [0, 2, 3]]),
    ]:
        edges = {
            pair(a, b): fixed(1)
            for ring in cycles
            for a, b in zip(ring, ring[1:] + ring[:1])
        }
        examples.append(
            {
                "name": name,
                **analyze(1 + max(max(r) for r in cycles), edges, True, True),
            }
        )
    g = {(0, 1): fixed(3)}
    for i in range(2, 18):
        g[0, i] = fixed(4)
        g[1, i] = fixed(5)
    examples.append({"name": "sixteen right triangles", **analyze(18, g, True)})
    return examples


def sugars() -> dict[str, Any]:
    """Relative thresholds on stored Euclidean triples, with no angle tests.

    The cyclodextrin host uses scaled fractional coordinates as Cartesian
    numbers. Its relative threshold is for that auxiliary metric only.
    """
    if __package__:
        from . import ring_profile_audit as profile
    else:
        import ring_profile_audit as profile
    results = {}
    for name in profile.DEFAULTS:
        xyz, edges = profile.parse(
            (profile.STRUCTURES / f"{name}-input.json").read_bytes()
        )
        scale = 10**9
        bands = {}
        for i, j in edges:
            s = sum((x - y) ** 2 for x, y in zip(xyz[i], xyz[j]))
            t = math.isqrt(s * scale**2)
            bands[i, j] = Window(F(t, scale), F(t + 1, scale))
        dec = peel(len(xyz), bands)
        require(dec.status == "feasible", "unexpected sugar core")
        best, eu = critical(bands)
        worst, el = critical(bands, adverse=True)
        require(best <= worst < 0, "invalid bound on nominally feasible lengths")
        results[name] = {
            "sites": len(xyz),
            "bonds": len(edges),
            "lower_edge": el,
            "upper_edge": eu,
            "radius_bounds": [str(-worst), str(-best)],
            "metric": (
                "Euclidean on scaled fractional coordinates, auxiliary only"
                if name == "cyclodextrin-host"
                else "Euclidean on stored integer coordinates"
            ),
        }
    return results


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    parser.add_argument("--coordinates", action="store_true")
    parser.add_argument("--counterexample", action="store_true")
    parser.add_argument("--critical", action="store_true")
    parser.add_argument("--sugars", action="store_true")
    args = parser.parse_args()
    try:
        if args.input:
            require(not args.sugars, "use --sugars without an input file")
            n, edges = parse(json.loads(args.input.read_text(), parse_float=F))
            out = analyze(n, edges, args.coordinates, args.counterexample)
            if args.critical:
                out["threshold"] = threshold(n, edges)
        elif args.critical or args.coordinates or args.counterexample:
            parser.error("supply a JSON file for these options")
        elif args.sugars:
            out = sugars()
        else:
            out = fixtures()
        print(json.dumps(out, indent=2, allow_nan=False))
    except (ValueError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
