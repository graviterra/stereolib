"""Complete labelled squared-distance tables from three rows and bond readings.

Pass JSON files containing distinct integer xyz triples and zero-based edges,
or omit paths to replay eleven stored frameworks. Reconstruction sees only
distance readings. Verification uses the input coordinates. Any sites
metadata, atom types and stereochemical assignments are ignored. Distances
use the stored triples as Cartesian coordinates, even for the cyclodextrin
host whose source triples are scaled fractional crystal coordinates.

Counts concern injective real realizations in three dimensions, identifying
global reflection. Alternative tables need not come from integer coordinates.
This is an exact replay on consistent data, with no measurement noise model.
"""

import argparse
import json
from collections import deque
from collections.abc import Callable, Sequence
from dataclasses import dataclass
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from pathlib import Path
from typing import TypeAlias, cast

Point: TypeAlias = tuple[int, int, int]
Anchors: TypeAlias = tuple[int, int, int]
Pair: TypeAlias = tuple[int, int]
Oracle: TypeAlias = Callable[[int, int], int]
Profile: TypeAlias = tuple[int, int, int]
Readings: TypeAlias = dict[Pair, int]

STRUCTURES = (
    Path(__file__).resolve().parents[1]
    / "output/six-vertex-manuscript/all-views/chemistry/structures"
)
DEFAULTS = [
    f"{shape}-12{seed}-{subset}"
    for shape in ("linear", "branched")
    for seed in ("", "-b")
    for subset in ("full", "heavy")
] + ["cyclodextrin-host", "glucopyranose", "fructofuranose"]


def parse(raw: bytes) -> tuple[list[Point], list[Pair]]:
    data = json.loads(raw)
    if not isinstance(data, dict):
        raise TypeError("expected an object with xyz and edges")
    xyz, edges = data.get("xyz"), data.get("edges")
    if not isinstance(xyz, list) or not isinstance(edges, list):
        raise TypeError("xyz and edges must be lists")
    points: list[Point] = []
    for p in xyz:
        if not isinstance(p, list) or len(p) != 3 or any(type(x) is not int for x in p):
            raise ValueError("expected integer coordinate triples")
        points.append(cast(Point, tuple(p)))
    if len(points) < 3 or len(set(points)) != len(points):
        raise ValueError("expected at least three sites and no coincident sites")
    pairs: set[Pair] = set()
    for edge in edges:
        if (
            not isinstance(edge, list)
            or len(edge) != 2
            or any(type(i) is not int or not 0 <= i < len(points) for i in edge)
            or edge[0] == edge[1]
        ):
            raise ValueError("expected two distinct site indices per edge")
        i, j = edge
        pairs.add((min(i, j), max(i, j)))
    return points, sorted(pairs)


def first_triangle(labels: Sequence[int], read: Oracle) -> Anchors | None:
    """For distinct points, the first two labels suffice to test collinearity."""
    if len(labels) < 3:
        return None
    a, b = labels[:2]
    u = read(a, b)
    for c in labels[2:]:
        v = read(a, c)
        if 4 * u * v > (u + v - read(b, c)) ** 2:
            return a, b, c
    return None


def connected_cuts(neighbors: list[set[int]]) -> list[int]:
    """Greedily remove a highest-degree site keeping the remainder connected."""
    remaining = set(range(len(neighbors)))
    chosen = []
    for _ in range(3):
        for i in sorted(remaining, key=lambda j: (-len(neighbors[j] & remaining), j)):
            unseen = remaining - {i}
            if not unseen:
                return []
            stack = [unseen.pop()]
            while stack:
                new = neighbors[stack.pop()] & unseen
                stack.extend(new)
                unseen.difference_update(new)
            if not unseen:
                remaining.remove(i)
                chosen.append(i)
                break
        else:
            return []
    return chosen


def designs(n: int, edges: list[Pair], read: Oracle) -> dict[str, Anchors]:
    first = first_triangle(range(n), read)
    if first is None:
        raise ValueError("all sites are collinear")
    neighbors: list[set[int]] = [set() for _ in range(n)]
    for i, j in edges:
        neighbors[i].add(j)
        neighbors[j].add(i)
    leaves = [i for i in range(n) if len(neighbors[i]) == 1]
    choices = {"first": first}
    for name, labels in (
        ("leaves", leaves),
        ("connected_cuts", connected_cuts(neighbors)),
    ):
        anchors = first_triangle(labels, read)
        if anchors is not None and anchors not in choices.values():
            choices[name] = anchors
    return choices


def exact(a: int, b: int) -> int:
    value, remainder = divmod(a, b)
    if remainder:
        raise ValueError("nonintegral quotient in integer-coordinate replay")
    return value


@dataclass
class Frame:
    delta: int
    scale: int
    profiles: list[Profile]

    @classmethod
    def from_rows(cls, anchors: Anchors, rows: list[list[int]]) -> "Frame":
        """Store (2u*x, delta*y, scale*h) in the notation of UniversalPlaneData."""
        _, b, c = anchors
        ra, rb, rc = rows
        u, v, q = ra[b], ra[c], ra[b] + ra[c] - rb[c]
        delta = 4 * u * v - q * q
        if u <= 0 or delta <= 0:
            raise ValueError("invalid anchor triangle")
        scale = 4 * u * delta
        profiles = []
        for a2, b2, c2 in zip(ra, rb, rc, strict=True):
            x = u + a2 - b2
            y = 2 * u * (v + a2 - c2) - q * x
            h = scale * a2 - delta * x * x - y * y
            if h < 0:
                raise ValueError("negative squared height")
            profiles.append((x, y, h))
        return cls(delta, scale, profiles)

    def core(self, i: int, j: int) -> int:
        x, y, h = self.profiles[i]
        s, t, k = self.profiles[j]
        return self.delta * (x - s) ** 2 + (y - t) ** 2 + h + k

    def components(self, observed: Readings) -> tuple[list[int], list[int]]:
        """Return roots and scaled signed products of each height with its root."""
        # H_i = scale*z_i². Relations carry U_ij = scale*z_i*z_j.
        # For integer input, U_ij is integral since delta is four times
        # the squared area of the parallelogram on the two anchor vectors.
        links: list[list[Pair]] = [[] for _ in self.profiles]
        groups: dict[Profile, list[int]] = {}
        for i, p in enumerate(self.profiles):
            group = groups.setdefault(p, [])
            if group:
                if not p[2] or len(group) > 1:
                    raise ValueError("profile multiplicity violates injectivity")
                j = group[0]
                links[i].append((j, -p[2]))
                links[j].append((i, -p[2]))
            group.append(i)
        for (i, j), distance in observed.items():
            product = exact(self.core(i, j) - self.scale * distance, 2)
            if product * product != self.profiles[i][2] * self.profiles[j][2]:
                raise ValueError(f"inconsistent squared distance at {(i, j)}")
            if product:
                links[i].append((j, product))
                links[j].append((i, product))

        roots: list[int] = []
        weights = [0] * len(links)
        for root, (_, _, height) in enumerate(self.profiles):
            if not height or weights[root]:
                continue
            roots.append(root)
            weights[root] = height
            stack = [root]
            while stack:
                i = stack.pop()
                for j, product in links[i]:
                    weight = exact(weights[i] * product, self.profiles[i][2])
                    if weights[j] and weights[j] != weight:
                        raise ValueError("inconsistent cycle of height products")
                    if not weights[j]:
                        weights[j] = weight
                        stack.append(j)
        return roots, weights

    def complete(self, observed: Readings) -> Readings:
        roots, weights = self.components(observed)
        if len(roots) > 1:
            raise ValueError("more than one table remains")
        height = self.profiles[roots[0]][2] if roots else 1
        result = {}
        for i, j in combinations(range(len(weights)), 2):
            product = exact(weights[i] * weights[j], height)
            result[i, j] = exact(self.core(i, j) - 2 * product, self.scale)
        return result


def replay(
    n: int, anchors: Anchors, bonds: Readings, read: Oracle
) -> dict[str, object]:
    rows = [[read(a, i) for i in range(n)] for a in anchors]
    frame = Frame.from_rows(anchors, rows)
    roots, _ = frame.components(bonds)
    # Each additional reading can join at most two components. A star
    # joins them all. Each coherent component flip preserves injectivity,
    # and flipping one endpoint changes a nonflat pair's distance.
    extra = {(roots[0], j): read(roots[0], j) for j in roots[1:]}
    table = frame.complete(bonds | extra)
    for (i, j), distance in table.items():
        if distance != read(i, j):
            raise AssertionError(f"failed reconstruction at {(i, j)}")
    flat = [i for i, p in enumerate(frame.profiles) if not p[2]]
    outside = sum(i not in anchors and j not in anchors for i, j in bonds)
    return {
        "anchors": anchors,
        "flat_labels": flat,
        "nonflat_profiles": len({p for p in frame.profiles if p[2]}),
        "components": len(roots),
        "component_representatives": roots,
        "tables_before_extra": 1 << max(len(roots) - 1, 0),
        "extra_required": len(extra),
        "extra_squared_distances": [(i, j, d) for (i, j), d in extra.items()],
        "distinct_pairs_measured": 3 * n - 6 + outside + len(extra),
        "pairs_verified": len(table),
    }


def check_general_position(xyz: list[Point], read: Oracle) -> None:
    """After replay, verify all triples without feeding coordinates to any design."""
    if len(xyz) < 4:
        raise ValueError("the design bound requires at least four labels")
    for i, (u, v, w) in enumerate(xyz):
        if len({read(i, j) for j in range(len(xyz))}) != len(xyz):
            raise ValueError("the design certificate requires distinct entries per row")
        rest = [(x - u, y - v, z - w) for x, y, z in xyz[i + 1 :]]
        for j, (a, b, c) in enumerate(rest):
            # A coplanar quadruple gives the same unoriented plane twice
            # with the first two labels fixed. Normalize its integer normal.
            normals: set[Point] = set()
            for x, y, z in rest[j + 1 :]:
                r, s, t = b * z - c * y, c * x - a * z, a * y - b * x
                g = gcd(r, s, t)
                if not g:
                    raise ValueError("collinear triple in design certificate")
                if (r or s or t) < 0:
                    g = -g
                normal = (r // g, s // g, t // g)
                if normal in normals:
                    raise ValueError("coplanar quadruple in design certificate")
                normals.add(normal)


def cycle_packing(n: int, edges: list[Pair]) -> list[list[int]]:
    """Find disjoint cycles greedily among shortest cycles through each bond."""
    neighbors: list[list[int]] = [[] for _ in range(n)]
    for i, j in edges:
        neighbors[i].append(j)
        neighbors[j].append(i)
    cycles: list[list[int]] = []
    for start, end in edges:
        # Find a return path with the selected bond removed.
        parent = {start: start}
        queue = deque([start])
        while queue and end not in parent:
            i = queue.popleft()
            for j in neighbors[i]:
                if j not in parent and (i, j) != (start, end):
                    parent[j] = i
                    queue.append(j)
        if end in parent:
            path = [end]
            while path[-1] != start:
                path.append(parent[path[-1]])
            cycles.append(path)
    used: set[int] = set()
    packing = []
    cycles.sort(key=len)
    for path in cycles:
        if used.isdisjoint(path):
            used.update(path)
            packing.append(path)
    return packing


def certificate(
    xyz: list[Point], edges: list[Pair], read: Oracle, costs: dict[str, int]
) -> dict[str, object]:
    """Bound the cost of every three-row design that includes every bond."""
    check_general_position(xyz, read)
    n = len(xyz)
    packing = cycle_packing(n, edges)
    # No extra flat labels or identical profiles. Thus c is the component
    # count of G minus the anchors, which has m residual bonds and n-3 sites.
    # 3n-6 + m + c-1 = 4n-10 + cycle rank. Three anchors destroy at most
    # three of the disjoint cycles. Each surviving cycle adds at least one.
    bound = 4 * n - 10 + max(0, len(packing) - 3)
    if min(costs.values()) < bound:
        raise AssertionError("observed cost below the design bound")
    return {
        "anchor_triples_covered": comb(n, 3),
        "vertex_disjoint_cycles": packing,
        "distinct_pair_lower_bound": bound,
        "certified_optimal_designs": [k for k, v in costs.items() if v == bound],
    }


def audit(path: Path, certify: bool = False) -> dict[str, object]:
    raw = path.read_bytes()
    xyz, edges = parse(raw)

    def read(i: int, j: int) -> int:
        x, y, z = xyz[i]
        a, b, c = xyz[j]
        return (x - a) ** 2 + (y - b) ** 2 + (z - c) ** 2

    bonds = {e: read(*e) for e in edges}
    n = len(xyz)
    results = {
        name: replay(n, anchors, bonds, read)
        for name, anchors in designs(n, edges, read).items()
    }
    report: dict[str, object] = {
        "file": path.name,
        "sha256": sha256(raw).hexdigest(),
        "labels": n,
        "bonds": len(bonds),
        "designs": results,
    }
    if certify:
        costs = {k: cast(int, v["distinct_pairs_measured"]) for k, v in results.items()}
        report["design_certificate"] = certificate(xyz, edges, read, costs)
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="*", type=Path, help="framework JSON files")
    parser.add_argument(
        "--certify-design",
        action="store_true",
        help="verify general position and bound all three-row designs including all bonds",
    )
    args = parser.parse_args()
    paths = args.files or [STRUCTURES / f"{name}-input.json" for name in DEFAULTS]
    reports = []
    for path in paths:
        try:
            reports.append(audit(path, args.certify_design))
        except (TypeError, ValueError, OSError) as exc:
            parser.error(f"{path}: {exc}")
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
