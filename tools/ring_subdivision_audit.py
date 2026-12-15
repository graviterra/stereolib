"""Spatial certificates for subdivided junction multigraphs of degree at most four.

A JSON request has "n" junctions and "chains" [i,j,[bond lengths...]].
Each chain has at least two positive rational lengths, and receives its own
internal sites. Parallel chains count separately. Loops are excluded.

For q the minimum number of links per path, a largest-to-smallest length
ratio strictly below 2q-1 guarantees feasibility. Junction prototypes give
open distances, allowing generic perturbation before inserting the hinges.
--bridge-error e requires two unit links per chain and constrains each
internal cosine to [-1/3-e,-1/3+e]. --angular verifies the sharp K5 witness.
At zero error, some decisions use external unit-distance theorems and
supply no coordinates. --coordinates otherwise illustrates a placement.
Both models require distinct sites, noncollinear incident bonds and disjoint
nonincident segments. Neither prescribes junction angles, hands, atomic radii
or energies.
"""

from __future__ import annotations

import argparse
import json
import math
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from random import Random
from typing import Any

if __package__:
    from . import ring_hinge_audit as h
else:
    import ring_hinge_audit as h

Chain = tuple[int, int, tuple[F, ...]]
Adj = list[set[int]]


def parse(data: dict[str, Any]) -> tuple[Adj, list[Chain]]:
    h.require(
        isinstance(data, dict) and isinstance(data.get("chains"), list),
        "expected n and chains",
    )
    n = data.get("n")
    if type(n) is not int or n < 0:
        raise ValueError("invalid junction count")
    adj: Adj = [set() for _ in range(n)]
    degrees = [0] * n
    chains = []
    for row in data["chains"]:
        h.require(isinstance(row, list) and len(row) == 3, "malformed chain")
        a, b, links = row
        h.require(
            all(type(i) is int and 0 <= i < n for i in (a, b)) and a != b,
            "expected distinct junctions in range",
        )
        h.require(
            isinstance(links, list) and len(links) >= 2, "expected at least two bonds"
        )
        lengths = tuple(h.rational(x) for x in links)
        h.require(min(lengths) > 0, "expected positive lengths")
        for i, j in ((a, b), (b, a)):
            adj[i].add(j)
            degrees[i] += 1
            h.require(degrees[i] <= 4, "junction degree exceeds four")
        chains.append((a, b, lengths))
    return adj, chains


def span(links: tuple[F, ...]) -> h.Window:
    total = sum(links, F(0))
    return h.Window(max(F(0), 2 * max(links) - total), total, True, True)


def bfs(adj: Adj, root: int, skip: tuple[int, ...] = ()) -> list[int]:
    order = [root]
    seen = {root, *skip}
    for v in order:
        for w in sorted(adj[v] - seen):
            order.append(w)
            seen.add(w)
    return order


def four_color(adj: Adj, component: list[int]) -> dict[int, int]:
    """Constructive Brooks coloring of one connected non-K5 component."""
    colors: dict[int, int] = {}

    def greedy(order: list[int]) -> None:
        # Every site except the root has a still uncolored parent.
        for x in reversed(order):
            used = {colors[i] for i in adj[x] if i in colors}
            colors[x] = min(set(range(4)) - used)

    for v in component:
        if len(adj[v]) < 4:
            greedy(bfs(adj, v))
            return colors

    # In a biconnected regular nonclique a suitable induced fork exists.
    # Giving its two leaves the same color frees one at the final root.
    for v in component:
        for i, j in combinations(sorted(adj[v]), 2):
            if i not in adj[j]:
                order = bfs(adj, v, (i, j))
                if len(order) == len(component) - 2:
                    colors[i] = colors[j] = 0
                    greedy(order)
                    return colors

    # At a cut vertex, color each side with that vertex last, then
    # permute each palette so the shared color is always zero.
    for v in component:
        if len(bfs(adj, min(adj[v]), (v,))) == len(component) - 1:
            continue
        for x in sorted(adj[v]):
            if x in colors:
                continue
            order = [v, *bfs(adj, x, (v,))]
            colors.pop(v, None)
            # Only this side's neighbors may constrain v.
            greedy(order[1:])
            first = min(set(range(4)) - {colors[y] for y in adj[v] if y in order})
            colors[v] = first
            for y in order:
                colors[y] = (colors[y] - first) % 4
        return colors
    raise ValueError("no four-color certificate")


def prototype(
    adj: Adj, component: list[int], windows: h.Graph, t: F
) -> tuple[str, dict[int, int], dict[h.Pair, F]] | None:
    """Exact squared chord lengths. K5 always has simple edges by degree."""
    edges = [(i, j) for i in component for j in adj[i] if i < j]
    if not edges:
        return "isolated", {component[0]: 0}, {}
    lo = max(windows[e].lo for e in edges)
    hi = min(windows[e].hi for e in edges)
    if lo >= hi:
        return None
    if not lo < t < hi:  # Also try a common chord outside the uniform guarantee.
        t = (lo + hi) / 2
    if len(component) != 5 or len(edges) != 10:
        colors = four_color(adj, component)
        h.require(all(colors[a] != colors[b] for a, b in edges), "improper coloring")
        return "tetrahedron", colors, {e: t * t for e in edges}
    if 3 * lo < 2 * t:
        colors = {v: i for i, v in enumerate(component)}
        return (
            "octahedron",
            colors,
            {
                (a, b): t * t if colors[a] // 2 == colors[b] // 2 else t * t / 2
                for a, b in edges
            },
        )
    # The long edge has U = L + twice the sum of all shorter links.
    # In the uniform regime U > 5t/3 > sqrt(8/3)t.
    apex = max(edges, key=lambda e: windows[e].hi)
    if 3 * windows[apex].hi ** 2 <= 8 * t * t:
        return None
    labels = [x for x in component if x not in apex] + list(apex)
    return (
        "bipyramid",
        {v: i for i, v in enumerate(labels)},
        {e: 8 * t * t / 3 if e == apex else t * t for e in edges},
    )


def analyze(data: dict[str, Any], coordinates: bool = False) -> dict[str, Any]:
    adj, chains = parse(data)
    links = [x for _, _, path in chains for x in path]
    q = min((len(path) for _, _, path in chains), default=2)
    low, high = min(links, default=F(1)), max(links, default=F(1))
    t = (low + high) / 2
    guaranteed = high < (2 * q - 1) * low
    result: dict[str, Any] = {
        "junctions": len(adj),
        "sites": len(adj) + len(links) - len(chains),
        "bonds": len(links),
        "q": q if chains else None,
        "ratio": str(high / low) if chains else None,
        "uniform_guarantee": guaranteed,
    }
    windows: h.Graph = {}
    for a, b, path in chains:
        e = h.pair(a, b)
        w = span(path)
        windows[e] = windows[e].meet(w) if e in windows else w
        if not windows[e].valid():
            h.require(not guaranteed, "empty interval inside the ratio bound")
            return {
                **result,
                "status": "infeasible",
                "parallel": e,
                "empty_open_interval": [str(windows[e].lo), str(windows[e].hi)],
            }
    parts = []
    squares = {}
    seen = set()
    for v in range(len(adj)):
        if v in seen:
            continue
        comp = bfs(adj, v)
        seen.update(comp)
        plan = prototype(adj, comp, windows, t)
        if plan is None:
            h.require(not guaranteed, "missing prototype inside the ratio bound")
            return {**result, "status": "unresolved", "component": comp}
        name, colors, lengths2 = plan
        scale2 = min(lengths2.values(), default=t * t) * (
            2 if name == "octahedron" else 1
        )
        parts.append(
            {"prototype": name, "slots": sorted(colors.items()), "scale2": str(scale2)}
        )
        squares.update(lengths2)
    # |d-L|=(d²-L²)/(d+L) and |U-d|=(U²-d²)/(U+d).
    # Moving each endpoint by less than margin/4 preserves every chord.
    margin = low
    chords = []
    for (i, j), w in sorted(windows.items()):
        d2 = squares[i, j]
        slack = min(d2 - w.lo**2, w.hi**2 - d2) / (2 * w.hi)
        h.require(slack > 0, "chord missed open interval")
        margin = min(margin, slack)
        chords.append([i, j, str(w.lo), str(d2), str(w.hi)])
    result.update(
        status="feasible",
        components=parts,
        chords_lo_d2_hi=chords,
        perturbation_radius=str(margin / 4),
    )
    if coordinates:
        try:
            result["floating"] = spatial(parts, chains, len(adj), float(margin / 4))
        except (ArithmeticError, ValueError) as exc:
            result["floating_failure"] = str(exc)
    return result


def centers(name: str) -> list[h.Point]:
    if name == "isolated":
        return [(0, 0, 0)]
    if name == "tetrahedron":
        return [
            h.scale(1 / math.sqrt(8), p)
            for p in ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
        ]
    if name == "octahedron":
        return [(0.5, 0, 0), (-0.5, 0, 0), (0, 0.5, 0), (0, -0.5, 0), (0, 0, 0.5)]
    r = 1 / math.sqrt(3)
    return [
        (r, 0, 0),
        (-r / 2, 0.5, 0),
        (-r / 2, -0.5, 0),
        (0, 0, r * math.sqrt(2)),
        (0, 0, -r * math.sqrt(2)),
    ]


def verify(xyz: list[h.Point], bonds: h.Lengths) -> dict[str, Any]:
    """Skew supporting lines are sufficient for nonincident disjointness."""
    tol = 1e-10
    gap = min((math.dist(x, y) for x, y in combinations(xyz, 2)), default=1.0)
    h.require(gap > 0, "coincident sites")
    err = max(
        (abs(math.dist(xyz[a], xyz[b]) / float(v) - 1) for (a, b), v in bonds.items()),
        default=0.0,
    )
    h.require(err < tol, "length error too large")
    dirs = {e: h.unit(h.sub(xyz[e[0]], xyz[e[1]])) for e in bonds}
    incident = skew = 0
    for ((a, b), u), ((c, d), v) in combinations(dirs.items(), 2):
        normal = h.cross(u, v)
        if a in (c, d) or b in (c, d):
            h.require(math.hypot(*normal) > tol, "nearly collinear incident pair")
            incident += 1
        else:
            delta = h.unit(h.sub(xyz[a], xyz[c]))
            h.require(abs(h.dot(normal, delta)) > tol, "nearly coplanar disjoint pair")
            skew += 1
    return {
        "xyz": xyz,
        "max_relative_error": err,
        "min_separation": gap,
        "incident_pairs": incident,
        "skew_pairs": skew,
    }


def spatial(
    parts: list[dict[str, Any]],
    chains: list[Chain],
    n: int,
    radius: float,
    sharp: list[h.Point] | None = None,
) -> dict[str, Any]:
    """Sample open junction balls, then insert each path by strict triangles."""
    rng = Random(31419)

    def random_vector() -> h.Point:
        return rng.gauss(0, 1), rng.gauss(0, 1), rng.gauss(0, 1)

    xyz: list[h.Point] = [(0.0, 0.0, 0.0) for _ in range(n)]
    bonds: h.Lengths = {}
    pinned: dict[h.Pair, h.Point] = {}
    for part in parts:
        # Rigid motions separate components, including repeated exact
        # angular prototypes whose junctions cannot be perturbed.
        u = h.unit(random_vector())
        v = h.unit(h.cross(u, random_vector()))
        w = h.cross(u, v)
        side = math.sqrt(float(F(part["scale2"])))
        shift = h.scale(side, random_vector())

        def place(p: h.Point, u=u, v=v, w=w, shift=shift) -> h.Point:
            return h.sub((h.dot(p, u), h.dot(p, v), h.dot(p, w)), shift)

        if part["prototype"] == "sharp_K5":
            if sharp is None:
                raise ValueError("missing exact K5 witness")
            labels = [x for x, _ in part["slots"]]
            for x, i in part["slots"]:
                xyz[x] = place(sharp[i])
            for k, (x, y) in enumerate(combinations(labels, 2), 5):
                pinned[h.pair(x, y)] = place(sharp[k])
            continue
        base = centers(part["prototype"])
        for x, k in part["slots"]:
            jitter = h.scale(radius * rng.random(), h.unit(random_vector()))
            xyz[x] = place(h.sub(h.scale(side, base[k]), jitter))
    for start, end, links in chains:
        e = h.pair(start, end)
        if e in pinned:
            x = len(xyz)
            xyz.append(pinned[e])
            bonds[start, x], bonds[end, x] = links
            continue
        suffix = [h.fixed(x) for x in links]
        for i in reversed(range(len(links) - 1)):
            suffix[i] = suffix[i].series(suffix[i + 1])
        a = start
        for i, r in enumerate(links[:-1]):
            d = math.dist(xyz[a], xyz[end])
            _, s = h.fixed(r).sides(suffix[i + 1], F(d))
            axis = h.unit(h.sub(xyz[end], xyz[a]))
            z = (float(r) ** 2 - float(s) ** 2 + d * d) / (2 * d)
            offset = math.sqrt((float(r) - z) * (float(r) + z))
            normal = h.unit(h.cross(axis, random_vector()))
            center = h.sub(xyz[a], h.scale(-z, axis))
            x = len(xyz)
            xyz.append(h.sub(center, h.scale(-offset, normal)))
            bonds[h.pair(a, x)] = r
            a = x
        bonds[h.pair(a, end)] = links[-1]
    return verify(xyz, bonds)


def angular_points(r: int) -> list[tuple[int, int, int]]:
    """Affine integer polynomials at r. Divide by 2√57 at r = √3.

    The three equatorial sites and two poles form a triangular bipyramid.
    For a mixed bridge the squared offset from the midpoint is 116.
    One perpendicular choice is (4√3,2s,8s), then rotate by 120°.
    Internal labels 5 through 14 follow lexicographic junction pairs.
    """
    xyz = [(16, 0, 0), (-8, 8 * r, 0), (-8, -8 * r, 0), (0, 0, 8 * r), (0, 0, -8 * r)]
    bridges = {
        (0, 1): (4, 4 * r, 6),
        (0, 2): (4, -4 * r, -6),
        (1, 2): (-8 - 3 * r, 0, 3),
        (3, 4): (6, 0, 0),
    }
    for pole, s in ((3, 1), (4, -1)):
        z = s * (8 + 4 * r)
        bridges[0, pole] = (8 + 4 * r, 2 * s, z)
        bridges[1, pole] = (-4 - (2 + s) * r, 6 - s + 4 * r, z)
        bridges[2, pole] = (-4 - (2 - s) * r, -6 - s - 4 * r, z)
    return xyz + [bridges[e] for e in combinations(range(5), 2)]


def angular_xyz() -> list[h.Point]:
    p0, p1 = angular_points(0), angular_points(1)
    return [
        h.scale(1 / math.sqrt(228), h.sub(a, h.scale(-math.sqrt(3), h.sub(b, a))))
        for a, b in zip(p0, p1)
    ]


def angular(coordinates: bool = True) -> dict[str, Any]:
    """Exact polynomial verification of the sharp unit-link K5 example.

    For deg p ≤ 3, write p(√3) = A+B√3. The symmetric values at ±1,±2
    interpolate the even and odd parts, each linear in the squared argument.
    The checks use only integer subtraction, multiplication and addition.
    """
    samples = [angular_points(r) for r in (-2, -1, 1, 2)]
    pairs = list(combinations(range(5), 2))
    bonds = {(v, x): F(1) for x, e in enumerate(pairs, 5) for v in e}

    def reduced(values: list[float]) -> tuple[int, int]:
        h.require(all(type(x) is int for x in values), "lost exact arithmetic")
        a, b, c, d = map(int, values)
        # Return (6A,6B).
        return 2 * (a + d) + b + c, d - a + c - b

    def squared(i: int, j: int) -> F:
        vecs = [h.sub(p[i], p[j]) for p in samples]
        a, b = reduced([h.dot(d, d) for d in vecs])
        h.require(b == 0, "expected rational squared distance")
        return F(a, 6 * 228)

    h.require(len(set(zip(*samples))) == 15, "coincident sites")
    h.require(all(squared(i, j) == 1 for i, j in bonds), "nonunit link")
    distances = [squared(i, j) for i, j in pairs]
    cosines = [1 - d / 2 for d in distances]
    error = max(abs(c + F(1, 3)) for c in cosines)
    h.require(
        error == F(20, 57) and 7 * max(distances) == 12 * min(distances),
        "angular bound",
    )
    incident = skew = 0
    for (i, j), (k, l) in combinations(bonds, 2):
        normals = [h.cross(h.sub(p[i], p[j]), h.sub(p[k], p[l])) for p in samples]
        if i == k or j == l:
            h.require(
                any(reduced(list(col)) != (0, 0) for col in zip(*normals)),
                "collinear incident pair",
            )
            incident += 1
        else:
            dets = [h.dot(v, h.sub(p[i], p[k])) for p, v in zip(samples, normals)]
            h.require(reduced(dets) != (0, 0), "coplanar disjoint pair")
            skew += 1
    result: dict[str, Any] = {
        "scope": "K5 with one two-unit-link bridge per pair, bridge angles only",
        "squared_distances": list(map(str, distances)),
        "bridge_cosines": list(map(str, cosines)),
        "max_abs_cosine_error": str(error),
        "unit_bonds": len(bonds),
        "incident_pairs": incident,
        "skew_pairs": skew,
    }
    if coordinates:
        result["floating"] = verify(angular_xyz(), bonds)
    return result


def zero_embedding_theorem(adj: Adj, comp: list[int]) -> dict[str, Any] | None:
    """Apply only after ruling out K3,3 on the simple junction graph.

    With zero error each squared junction span is 8/3. Scale an injective
    unit-distance embedding by sqrt(8/3). Extra equalities on nonedges
    are allowed. Parallel bridges share a span but their internal sites
    can be placed independently on its nondegenerate hinge circle.
    """
    degree = max(len(adj[x]) for x in comp)
    edges = sum(len(adj[x]) for x in comp) // 2
    if degree <= 3:
        source = "Frankl, Kupavskii and Swanepoel (2020), Theorem 1"
        doi = "10.1016/j.jcta.2019.105146"
        applies = "Simple maximum degree at most three, K3,3 excluded"
    elif edges <= 9:
        source = "House (2013), minimum edge count and uniqueness of K3,3"
        doi = "10.1016/j.disc.2013.05.005"
        applies = "At most nine distinct edges, K3,3 excluded"
    else:
        return None
    return {
        "vertices": comp,
        "simple_max_degree": degree,
        "distinct_edges": edges,
        "evidence": "external theorem",
        "theorem": source,
        "url": f"https://doi.org/{doi}",
        "applies": applies,
        "scale2": "8/3",
    }


def bridge_angles(
    data: dict[str, Any], error: F, coordinates: bool = False
) -> dict[str, Any]:
    """Classify all strictly positive tolerances and some exact-angle requests.

    Two unit links with terminal distance d have internal cosine 1-d²/2.
    In R³, any five points have 12 min d² ≤ 7 max d² by Radon partition.
    This obstructs K5 below 20/57. At equality its exact witness suffices.
    """
    adj, chains = parse(data)
    error = h.rational(error)
    h.require(error >= 0, "expected nonnegative bridge cosine tolerance")
    h.require(
        all(path == (1, 1) for _, _, path in chains),
        "expected two unit links per chain",
    )
    n = len(adj)
    result: dict[str, Any] = {
        "junctions": n,
        "sites": n + len(chains),
        "bonds": 2 * len(chains),
        "bridge_cosine_error_at_most": str(error),
    }
    if error == 0:
        # Three distinct points cannot all lie at equal distance from
        # three fixed distinct centers. For collinear centers the two
        # bisectors are disjoint, otherwise they cut a sphere in ≤2 points.
        common: dict[tuple[int, ...], list[int]] = {}
        for v, nb in enumerate(adj):
            for triple in combinations(sorted(nb), 3):
                group = common.setdefault(triple, [])
                group.append(v)
                if len(group) == 3:
                    return {**result, "status": "infeasible", "K3_3": [triple, group]}

    # For d0² = 8/3, moving each endpoint by at most δ changes d² by
    # at most 2δ(d+d0) < 8δ, since d ≤ d0 + 1/16 < 2.
    radius = min(F(1, 32), error / 8)
    parts = []
    seen = set()
    unknown = []
    external = False
    sharp = None
    for v in range(n):
        if v in seen:
            continue
        comp = bfs(adj, v)
        seen.update(comp)
        if len(comp) == 5 and all(len(adj[x]) == 4 for x in comp):
            if error < F(20, 57):
                return {
                    **result,
                    "status": "infeasible",
                    "K5": comp,
                    "min_required_error": "20/57",
                }
            if sharp is None:
                sharp = angular(False)
            # K5 uses the exact unperturbed realization even at equality.
            parts.append(
                {
                    "prototype": "sharp_K5",
                    "slots": list(zip(comp, range(5))),
                    "scale2": "1",
                    "perturbation_radius": "0",
                }
            )
        elif error == 0 and len(comp) > 4:
            theorem = zero_embedding_theorem(adj, comp)
            if theorem is None:
                unknown.append(comp)
            else:
                external = True
                parts.append(theorem)
        else:
            colors = (
                four_color(adj, comp) if error else {x: i for i, x in enumerate(comp)}
            )
            h.require(
                all(colors[x] != colors[y] for x in comp for y in adj[x]),
                "improper coloring",
            )
            parts.append(
                {
                    "prototype": "tetrahedron",
                    "slots": sorted(colors.items()),
                    "scale2": "8/3",
                    "perturbation_radius": str(radius),
                }
            )
    if external:
        result["external_scope"] = (
            "Injective unit-distance embeddings in R³, scaled to squared span 8/3. "
            "Parallel chains count once for junction adjacency and retain separate "
            "internal sites. The cited existence results are external to Lean."
        )
        result["coordinates_unavailable"] = (
            "The theorem-based components supply existence only."
        )
    if unknown:
        return {
            **result,
            "status": "unresolved",
            "components": unknown,
            "resolved_components": parts,
        }
    result.update(status="feasible", components=parts)
    if coordinates and not external:
        try:
            fixed = angular_xyz() if sharp else None
            floating = spatial(parts, chains, n, float(radius), fixed)
            xyz = floating["xyz"]
            errors = [
                abs(h.dot(h.sub(xyz[a], xyz[k]), h.sub(xyz[b], xyz[k])) + 1 / 3)
                for k, (a, b, _) in enumerate(chains, n)
            ]
            worst = max(errors, default=0.0)
            h.require(worst <= float(error) + 1e-10, "bridge angle error too large")
            floating["max_abs_cosine_error"] = worst
            result["floating"] = floating
        except (ArithmeticError, ValueError) as exc:
            result["floating_failure"] = str(exc)
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("input", type=Path, nargs="?")
    source.add_argument("--angular", action="store_true")
    parser.add_argument("--coordinates", action="store_true")
    parser.add_argument("--bridge-error", metavar="E")
    args = parser.parse_args()
    try:
        if args.angular:
            if args.bridge_error is not None:
                parser.error("--bridge-error requires an input graph")
            result = angular()
        else:
            error = None if args.bridge_error is None else F(args.bridge_error)
            data = json.loads(args.input.read_text(), parse_float=F)
            result = (
                analyze(data, args.coordinates)
                if error is None
                else bridge_angles(data, error, args.coordinates)
            )
        print(json.dumps(result, indent=2, allow_nan=False))
    except (ValueError, ZeroDivisionError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
