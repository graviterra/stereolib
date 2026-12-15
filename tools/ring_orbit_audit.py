"""Audit whether chiral path components admit consistent handedness signs.

Use a JSON object with an integer n and two arrays of zero-based index
pairs. A "direct" match requires equal signs, a "mirror" match opposite
signs. Both relations are undirected. Self-matches and parallel edges
are permitted. A certificate gives either a full ±1 assignment or a
closed walk [source, kind, target] with an odd number of mirror edges.
Run with GRAPH.json --verify CERT.json to check a certificate directly.

With no arguments, match exact endpoints from three pentagon models in
UniversalOrbitPucker*.lean. The chiral arcs are supplied analytically.
This tool checks the samples and their signed matches. Establishing that
the arcs cover the configurations requires a separate geometric argument.
"""

import argparse
import json
from collections import deque
from dataclasses import dataclass
from itertools import combinations_with_replacement, product
from pathlib import Path
from typing import Any

Step = tuple[int, str, int]
Report = dict[str, Any]
KINDS = ("direct", "mirror")


@dataclass(frozen=True)
class Graph:
    n: int
    edges: tuple[Step, ...]


def _index(n: int, x: object) -> bool:
    return type(x) is int and 0 <= x < n


def parse(data: Any) -> Graph:
    if not isinstance(data, dict) or set(data) != {"n", *KINDS}:
        raise ValueError("expected n, direct and mirror")
    n = data["n"]
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    if not all(isinstance(data[kind], list) for kind in KINDS):
        raise ValueError("direct and mirror must both contain lists of pairs")
    edges = []
    for kind in KINDS:
        for row in data[kind]:
            if (
                not isinstance(row, list)
                or len(row) != 2
                or not all(_index(n, x) for x in row)
            ):
                raise ValueError(f"invalid {kind} pair")
            edges.append((row[0], kind, row[1]))
    return Graph(n, tuple(edges))


def _conflict(parent: dict[int, tuple[int, str]], i: int, kind: str, j: int) -> Report:
    def ancestors(u: int) -> list[Step]:
        path = []
        while u in parent:
            v, label = parent[u]
            path.append((u, label, v))
            u = v
        return path

    left, right = ancestors(i), ancestors(j)
    while left and right and left[-1] == right[-1]:
        left.pop()
        right.pop()
    walk = [[v, label, u] for u, label, v in reversed(left)]
    walk.append([i, kind, j])
    walk.extend([u, label, v] for u, label, v in right)
    return {"walk": walk}


def solve(graph: Graph) -> Report:
    """Propagate signs in a spanning forest in O(n + edges) work."""
    neighbors: list[list[tuple[int, str]]] = [[] for _ in range(graph.n)]
    for i, kind, j in graph.edges:
        neighbors[i].append((j, kind))
        neighbors[j].append((i, kind))
    hands = [0] * graph.n
    parent = {}
    for root in range(graph.n):
        if hands[root]:
            continue
        hands[root] = 1
        queue = deque([root])
        while queue:
            i = queue.popleft()
            for j, kind in neighbors[i]:
                expected = hands[i] if kind == "direct" else -hands[i]
                if hands[j] == 0:
                    hands[j] = expected
                    parent[j] = (i, kind)
                    queue.append(j)
                elif hands[j] != expected:
                    return _conflict(parent, i, kind, j)
    return {"hands": hands}


def verify(graph: Graph, report: Any) -> None:
    """Check the certificate against the original edges without solving."""
    if not isinstance(report, dict) or set(report) not in ({"hands"}, {"walk"}):
        raise ValueError("expected exactly one certificate type")
    if "hands" in report:
        hands = report["hands"]
        if (
            not isinstance(hands, list)
            or len(hands) != graph.n
            or any(type(x) is not int or abs(x) != 1 for x in hands)
        ):
            raise ValueError("expected one integer sign per vertex")
        for i, kind, j in graph.edges:
            if hands[i] * hands[j] != (1 if kind == "direct" else -1):
                raise ValueError("signs conflict with an edge")
        return

    walk = report["walk"]
    if not isinstance(walk, list) or not walk:
        raise ValueError("expected a nonempty walk")
    allowed = set(graph.edges) | {(j, kind, i) for i, kind, j in graph.edges}
    mirrors = 0
    previous = None
    for step in walk:
        if not isinstance(step, list) or len(step) != 3:
            raise ValueError("expected triples of source, kind, target")
        i, kind, j = step
        if not _index(graph.n, i) or not _index(graph.n, j) or kind not in KINDS:
            raise ValueError("invalid walk step")
        if (i, kind, j) not in allowed or (previous is not None and i != previous):
            raise ValueError("missing or disconnected edge")
        mirrors += kind == "mirror"
        previous = j
    if previous != walk[0][0] or mirrors % 2 != 1:
        raise ValueError("expected a closed walk of odd mirror parity")


Pose = tuple[int, int, int, int]
Point = tuple[int, int, int]


def _check_pose(p: Pose) -> None:
    """Planar unit 1/2 and height unit √3/2 give an integer scaled Gram form."""
    x, y, z, w = p
    points = [(0, 0, 0), (2, 0, 0), (2, y, z), (x, 2, w), (0, 2, 0)]

    def bond(i: int, j: int) -> Point:
        a, b, c = points[i % 5]
        d, e, f = points[j % 5]
        return a - d, b - e, c - f

    def dot4(a: Point, b: Point) -> int:
        return a[0] * b[0] + a[1] * b[1] + 3 * a[2] * b[2]

    if len(set(points)) != 5 or (z, w) == (0, 0):
        raise ValueError("expected five distinct noncoplanar sites")
    for i in range(5):
        edge = bond(i + 1, i)
        if dot4(edge, edge) != 4:
            raise ValueError("pentagon edge is not unit length")
        if i in (0, 1, 4) and dot4(edge, bond(i - 1, i)) != 0:
            raise ValueError("expected a right angle at O, P and Q")


def _matches(a: Pose, b: Pose, paired: bool, mirror: bool) -> bool:
    # In the OPQ frame, exchanging P,Q and T,U requires interchanging
    # planar axes and negating the third axis for a proper rotation.
    x, y, z, w = b
    if mirror:
        z, w = -z, -w
    return a == (x, y, z, w) or (paired and a == (y, x, -w, -z))


def pentagons() -> Report:
    # The cut arcs meet in normalized shape, at distinct laboratory
    # translations. Those translations drop out of proper matches.
    north, east = (2, 1, 1, 0), (1, 2, 0, 1)
    south, west = (2, 1, -1, 0), (1, 2, 0, -1)
    poses = [north, east, south, west]
    for p in poses:
        _check_pose(p)
    arcs = {
        "labelled": [poses],
        "paired": [[p for p in poses if s * (p[2] - p[3]) > 0] for s in (1, -1)],
        "cut": [[north, east], [east, south]],
    }
    result = {}
    for name, groups in arcs.items():
        data: Report = {"n": len(groups)}
        for kind in KINDS:
            data[kind] = [
                [i, j]
                for i, j in combinations_with_replacement(range(len(groups)), 2)
                if any(
                    _matches(a, b, name == "paired", kind == "mirror")
                    for a, b in product(groups[i], groups[j])
                )
            ]
        graph = parse(data)
        report = solve(graph)
        verify(graph, report)
        result[name] = {"graph": data, "certificate": report}
    return result


def _unique(items: list[tuple[str, Any]]) -> Report:
    data = dict(items)
    if len(data) != len(items):
        raise ValueError("duplicate JSON key")
    return data


def read(path: Path) -> object:
    return json.loads(path.read_text(encoding="utf-8"), object_pairs_hook=_unique)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph", type=Path, nargs="?")
    parser.add_argument("--verify", type=Path, metavar="CERT")
    args = parser.parse_args()
    try:
        if args.graph is None:
            if args.verify:
                parser.error("--verify requires a graph")
            result = pentagons()
        else:
            graph = parse(read(args.graph))
            if args.verify:
                verify(graph, read(args.verify))
                result = {"verified": True}
            else:
                result = solve(graph)
                verify(graph, result)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
