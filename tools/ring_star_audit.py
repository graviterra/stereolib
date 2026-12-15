"""Test every open half-space at the stars of a rational drawing in R³.

Input JSON has "sites" (distinct triples of integers or rational strings)
and "edges" (undirected pairs of distinct zero-based indices, no repeats).
Success certifies that every open half-space through any site contains
linearly independent incident displacements. Output rows are in decreasing
height order. Read "order" backwards, treating sites without a row as free
placements. Each listed pin has already been placed.

Failure exhibits a dependent subset in one open half-space. A different
order may still work. No tests of steric clearance, energy or stability
are included.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from typing import Any

Vector = tuple[F, F, F]


def rational(x: Any) -> F:
    if type(x) not in (int, str):
        raise ValueError("coordinates must be integers or rational strings")
    try:
        return F(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(f"invalid coordinate {x!r}") from exc


def parse(data: dict[str, Any]) -> tuple[list[Vector], list[set[int]]]:
    if (
        not isinstance(data, dict)
        or set(data) != {"sites", "edges"}
        or not all(isinstance(rows, list) for rows in data.values())
    ):
        raise ValueError("expected sites and edges lists")
    sites = []
    for row in data["sites"]:
        if not isinstance(row, list) or len(row) != 3:
            raise ValueError("expected three coordinates per site")
        sites.append((rational(row[0]), rational(row[1]), rational(row[2])))
    if len(set(sites)) != len(sites):
        raise ValueError("a strict height order requires distinct sites")
    adj: list[set[int]] = [set() for _ in sites]
    for edge in data["edges"]:
        if (
            not isinstance(edge, list)
            or len(edge) != 2
            or not all(type(i) is int and 0 <= i < len(sites) for i in edge)
        ):
            raise ValueError("expected two valid site indices per edge")
        i, j = edge
        if i == j or j in adj[i]:
            raise ValueError("loops and repeated undirected edges are invalid")
        adj[i].add(j)
        adj[j].add(i)
    return sites, adj


def dot(u: Vector, v: Vector) -> F:
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def sub(u: Vector, v: Vector) -> Vector:
    return u[0] - v[0], u[1] - v[1], u[2] - v[2]


def combine(vs: list[Vector], weights: list[F]) -> Vector:
    x = y = z = F(0)
    for v, w in zip(vs, weights, strict=True):
        x += w * v[0]
        y += w * v[1]
        z += w * v[2]
    return x, y, z


def solve_gram(basis: list[Vector], rhs: list[F]) -> list[F]:
    """Solve the at most 3 x 3 positive-definite Gram system exactly."""
    rows = [[dot(v, u) for u in basis] + [r] for v, r in zip(basis, rhs, strict=True)]
    for k, row in enumerate(rows):
        pivot = row[k]
        if pivot <= 0:
            raise ArithmeticError("dependent basis")
        rows[k] = [v / pivot for v in row]
        for i, other in enumerate(rows):
            if i != k:
                rows[i] = [
                    v - other[k] * w for v, w in zip(other, rows[k], strict=True)
                ]
    return [row[-1] for row in rows]


def decompose(rays: dict[int, Vector]) -> tuple[list[int], dict[int, list[F]]]:
    """Greedily choose a basis, then express each remaining ray in it."""
    labels = []
    basis = []
    columns = {}
    for j, v in rays.items():
        coeff = solve_gram(basis, [dot(v, u) for u in basis])
        if combine(basis, coeff) == v:
            columns[j] = coeff
        else:
            labels.append(j)
            basis.append(v)
    for c in columns.values():
        c.extend([F(0)] * (len(labels) - len(c)))
    return labels, columns


def obstruction(
    rays: dict[int, Vector], basis: list[int], cols: dict[int, list[F]]
) -> dict | None:
    """Construct a direction with positive dot products on a dependent subset."""
    vectors = [rays[i] for i in basis]

    def certificate(reason, k, readings, extra, weights):
        direction = combine(vectors, solve_gram(vectors, readings))
        pairs = [(i, w) for i, w in zip(basis + extra, weights, strict=True) if w]
        ids = [i for i, _ in pairs]
        w = [v for _, v in pairs]
        if (
            not ids
            or any(dot(direction, rays[i]) <= 0 for i in ids)
            or any(combine([rays[i] for i in ids], w))
        ):
            raise ArithmeticError("invalid local obstruction")
        return {
            "reason": reason,
            "basis_neighbor": basis[k],
            "neighbors": ids,
            "direction": list(map(str, direction)),
            "dependence": list(map(str, w)),
        }

    for j, c in cols.items():
        for k, u in enumerate(c):
            if u > 0:
                readings = [F(1)] * len(basis)
                readings[k] = (1 + sum(map(abs, c))) / u
                return certificate(
                    "positive_coefficient", k, readings, [j], [-a for a in c] + [F(1)]
                )
    owner = {}
    for j, c in cols.items():
        for k, u in enumerate(c):
            if not u:
                continue
            if k in owner:
                i = owner[k]
                a = cols[i]
                # Cancel the shared basis element. Make both extra rays
                # positive by assigning that element a large negative reading.
                readings = [F(1)] * len(basis)
                readings[k] = -max((1 + sum(map(abs, v))) / abs(v[k]) for v in (a, c))
                weights = [a[k] * y - u * x for x, y in zip(a, c, strict=True)]
                return certificate(
                    "shared_support", k, readings, [i, j], weights + [u, -a[k]]
                )
            owner[k] = j
    return None


def height_order(sites: list[Vector]) -> tuple[int, list[int]]:
    # Each distinct pair excludes at most two integers via a nonzero quadratic.
    n = len(sites)
    for t in range(n * (n - 1) + 1):
        heights = [x + t * y + t * t * z for x, y, z in sites]
        if len(set(heights)) == n:
            return t, sorted(range(n), key=heights.__getitem__, reverse=True)
    raise ArithmeticError("no separating height")


def audit(data: dict[str, Any]) -> dict[str, Any]:
    """Check the local criterion, then emit one exact placement order.

    With disjoint supports, each extra column and its basis support
    form a separate minimally dependent set. Nonpositive coefficients
    make its dependence positive, so no such set fits a strict half-space.
    """
    sites, adj = parse(data)
    stars = []
    for i, neighbors in enumerate(adj):
        rays = {j: sub(sites[j], sites[i]) for j in sorted(neighbors)}
        basis, cols = decompose(rays)
        bad = obstruction(rays, basis, cols)
        star = {
            "site": i,
            "basis": basis,
            "columns": [
                {"neighbor": j, "coefficients": list(map(str, c))}
                for j, c in cols.items()
            ],
        }
        if bad:
            return {"status": "local_obstruction", "star": star, "witness": bad}
        stars.append(star)
    t, order = height_order(sites)
    rank = {v: k for k, v in enumerate(order)}
    rows = []
    for i in order:
        pins = sorted((j for j in adj[i] if rank[j] > rank[i]), key=rank.__getitem__)
        if not pins:
            continue
        rays = {j: sub(sites[j], sites[i]) for j in pins}
        if len(pins) > 3 or decompose(rays)[1]:
            raise ArithmeticError("dependent earlier neighbors")
        rows.append(
            {
                "site": i,
                "pins": pins,
                "squared_lengths": [str(dot(v, v)) for v in rays.values()],
            }
        )
    return {
        "status": "verified",
        "stars": stars,
        "direction": [1, t, t * t],
        "order": order,
        "rows": rows,
    }


def demo(name: str) -> dict:
    if name == "cube":
        sites = [list(v) for v in product((0, 1), repeat=3)]
        edges = [
            [i, j] for i, j in combinations(range(8), 2) if (i ^ j).bit_count() == 1
        ]
        return {"sites": sites, "edges": edges}
    if name in ("octahedral", "sheared"):
        e = [[1, 0, 0], [int(name == "sheared"), 1, 0], [0, 0, 1]]
        rays = e + [[-a for a in v] for v in e]
    elif name == "negative":
        rays = [[1, 0, 0], [0, 1, 0], ["1/3", "-2/5", 0]]
    elif name == "shared":
        rays = [[1, 0, 0], [0, 1, 0], [-1, 0, 0], [-1, -1, 0]]
    else:
        raise ValueError("unknown example")
    return {
        "sites": [[0, 0, 0], *rays],
        "edges": [[0, j + 1] for j in range(len(rays))],
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("input", type=Path, nargs="?")
    source.add_argument(
        "--demo", choices=["cube", "octahedral", "sheared", "negative", "shared"]
    )
    args = parser.parse_args()
    try:
        data = demo(args.demo) if args.demo else json.loads(args.input.read_text())
        print(json.dumps(audit(data), indent=2))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
