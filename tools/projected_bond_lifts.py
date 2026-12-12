#!/usr/bin/env python3
"""Recover every anchored height assignment from projected bonds and squared lengths.

The JSON input takes points [[x,y], ...], edges [[u,v,squared_length], ...],
optional anchor (default 0), and optional ordered-volume constraints, e.g.
{"sites":[0,1,2,3],"sign":"+"}. The undirected graph must be connected.
Coordinates and squared lengths may be integers, rational strings, or JSON
decimals. Distinct vertices can share their projected point or lifted point.
Each lift fixes the anchor height at zero. A height reflection counts separately
when it changes some height. --count-only suppresses the individual lifts.

The CLI encodes rational heights as rational strings, and other heights as
{"terms":[[d,c], ...]}, representing the sum of c*sqrt(d). The positive
integer radicands represent distinct rational square classes within the input;
they need not be squarefree. The Python lifts() iterator yields Fraction and
RadicalHeight values. Iteration can take exponential time in the vertex count.
"""

import argparse
import json
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import isqrt, lcm

if __package__:
    from .projected_volume_constraints import (
        _constraint_column, _coordinate, _parse_points, _read_problem, _records,
    )
else:
    from projected_volume_constraints import (
        _constraint_column, _coordinate, _parse_points, _read_problem, _records,
    )


@dataclass(frozen=True)
class RadicalHeight:
    """An exact nonrational height, with one nonzero coefficient per square class."""

    terms: tuple[tuple[int, Fraction], ...]


def _square_classes(residuals):
    """Express each sqrt(p/q) as sqrt(d) times a rational, without factoring."""
    basis = [1]
    classes = {}
    for r in sorted(set(residuals)):
        n = r.numerator * r.denominator
        for j, d in enumerate(basis):
            root = isqrt(n * d)
            if root * root == n * d:
                classes[r] = j, Fraction(root, r.denominator * d)
                break
        else:
            classes[r] = len(basis), Fraction(1, r.denominator)
            basis.append(n)
    return basis, classes


def _radical_sign(coefficients, basis):
    """Distinct square classes are Q-linearly independent, so refinement terminates."""
    terms = [(c, d) for c, d in zip(coefficients, basis) if c]
    if not terms:
        return 0
    if len(terms) == 1:
        return 1 if terms[0][0] > 0 else -1
    bits = 8
    while True:
        lower = upper = 0
        for c, d in terms:
            # Bounds for 2**bits * sqrt(d). Class 1 is exact.
            floor = isqrt(d << (2 * bits))
            ceil = floor + (d != 1)
            if c > 0:
                lower += c * floor
                upper += c * ceil
            else:
                lower += c * ceil
                upper += c * floor
        if lower > 0:
            return 1
        if upper < 0:
            return -1
        bits *= 2


def _walk(order, parents, chords, checks, basis, scale):
    # Height vectors use a common positive denominator scale. Chord and sign
    # comparisons therefore need only the integer numerators. The iterative
    # search also supports long zero-gradient paths without recursion.
    heights = [None] * len(order)
    heights[order[0]] = (0,) * len(basis)
    choices = [0] * len(order)

    def output(row):
        if not any(row[1:]):
            return Fraction(row[0], scale)
        return RadicalHeight(tuple((d, Fraction(c, scale)) for c, d in zip(row, basis) if c))

    depth = 1
    while depth:
        if depth == len(order):
            yield tuple(output(h) for h in heights)
            depth -= 1
            continue
        site = order[depth]
        parent, k, magnitude = parents[site]
        choice = choices[depth]
        if choice >= (2 if magnitude else 1):
            choices[depth] = 0
            depth -= 1
            continue
        choices[depth] += 1
        h = list(heights[parent])
        h[k] += magnitude if choice == 0 else -magnitude
        heights[site] = tuple(h)
        for other, cls, length in chords[site]:
            prev = heights[other]
            if abs(h[cls] - prev[cls]) != length or any(
                a != b for j, (a, b) in enumerate(zip(h, prev)) if j != cls
            ):
                break
        else:
            for sign, row in checks[site]:
                coefs = (sum(c * heights[i][j] for i, c in row) for j in range(len(basis)))
                if _radical_sign(coefs, basis) != sign:
                    break
            else:
                depth += 1


def lifts(points, edges, constraints=(), *, anchor=0):
    """Iterate all feasible height tuples in vertex order, with z[anchor] = 0."""
    points = _parse_points(points)
    n = len(points)
    if type(anchor) is not int or not 0 <= anchor < n:
        raise ValueError("anchor must be a vertex index in the nonempty projection")
    rows = [_constraint_column(points, item) for item in _records(constraints, "constraints")]
    adjacency = [[] for _ in points]
    pairs = []
    residuals = []
    for u, v, squared_length in _records(edges, "edges"):
        if any(type(i) is not int or not 0 <= i < n for i in (u, v)):
            raise ValueError("edge endpoint outside projection")
        dx, dy = (a - b for a, b in zip(points[u], points[v]))
        r = _coordinate(squared_length) - dx * dx - dy * dy
        idx = len(pairs)
        pairs.append((u, v))
        residuals.append(r)
        adjacency[u].append((v, idx))
        adjacency[v].append((u, idx))

    order = [anchor]
    tree_edges = {anchor: None}
    for u in order:
        for v, idx in adjacency[u]:
            if v not in tree_edges:
                tree_edges[v] = idx
                order.append(v)
    if len(order) != n:
        raise ValueError("projected bond graph must be connected")
    if any(r < 0 or (u == v and r != 0) for (u, v), r in zip(pairs, residuals)):
        return iter(())

    basis, classes = _square_classes(residuals)
    scale = lcm(*(c.denominator for _, c in classes.values()))
    ranks = {u: i for i, u in enumerate(order)}
    parents = [None] * n
    chords = [[] for _ in points]
    checks = [[] for _ in points]
    for idx, ((u, v), r) in enumerate(zip(pairs, residuals)):
        if u == v:
            continue
        if ranks[u] > ranks[v]:
            u, v = v, u
        cls, amount = classes[r]
        length = int(scale * amount)
        if idx == tree_edges[v]:
            parents[v] = (u, cls, length)
        else:
            chords[v].append((u, cls, length))
    for sign, row in rows:
        # Clear a positive denominator once for all candidate heights.
        den = lcm(*(c.denominator for c in row.values()))
        checks[max(row, key=ranks.__getitem__)].append(
            (sign, [(i, int(den * c)) for i, c in row.items() if c])
        )
    return _walk(order, parents, chords, checks, basis, scale)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    parser.add_argument("--count-only", action="store_true")
    args = parser.parse_args()
    try:
        problem = _read_problem(args.input)
        answers = lifts(problem["points"], problem["edges"], problem.get("constraints", ()),
                        anchor=problem.get("anchor", 0))
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    if args.count_only:
        print(json.dumps({"count": sum(1 for _ in answers)}))
        return

    def encode(v):
        if isinstance(v, Fraction):
            return str(v)
        return {"terms": [[d, str(c)] for d, c in v.terms]}

    print('{"lifts":[', end="")
    count = 0
    for h in answers:
        print(("," if count else "") + json.dumps([encode(v) for v in h]), end="")
        count += 1
    print('],"count":' + str(count) + "}")


if __name__ == "__main__":
    main()
