#!/usr/bin/env python3
"""Decide ordered tetrahedral volume signs for one fixed rational projection.

Run with a JSON filename or read stdin. For example:
  {"points":[[0,0],[1,0],[0,1],[1,1]],
   "constraints":[{"sites":[0,1,2,3],"sign":"+"}]}

Point indices start at zero. A row (a,b,c,d) has volume determinant
det(P_b-P_a,P_c-P_a,P_d-P_a), with P_i = (x_i,y_i,height_i).
Coordinates may be integers, rational strings or finite JSON decimals.
Signs may be 1, -1, 0 or the strings "+", "-", "0".

A feasible result carries an integer height per site. An infeasible result
carries a rational multiplier per input constraint. Multiply each strict
row by its requested sign before applying its multiplier. The resulting
combination of all rows vanishes, the strict multipliers are nonnegative
and sum to one, and the zero-sign multipliers are unrestricted.
"""

import argparse
import json
import sys
from collections.abc import Mapping
from fractions import Fraction
from math import lcm


def _read_problem(stream):
    # A compact rational exponent can produce an exact witness with arbitrarily
    # many integer digits. Only the standalone CLI changes the interpreter limit.
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    problem = json.load(stream, parse_float=Fraction)
    if not isinstance(problem, dict):
        raise ValueError("the input must be a JSON object")
    return problem


def _records(value, field):
    # Keep ordinary Python iterators usable while rejecting JSON strings and
    # objects, including empty ones, before their contents can be iterated.
    if isinstance(value, (str, bytes, Mapping)):
        raise ValueError(f"{field} must be an array")
    try:
        return iter(value)
    except TypeError:
        raise ValueError(f"{field} must be an array") from None


def _coordinate(value):
    if isinstance(value, bool) or not isinstance(value, (int, str, Fraction)):
        raise ValueError("use an integer or an exact rational coordinate")
    return Fraction(value)


def _parse_points(points):
    result = []
    for point in _records(points, "points"):
        if not isinstance(point, (list, tuple)) or len(point) != 2:
            raise ValueError("each point needs two coordinates")
        result.append(tuple(_coordinate(value) for value in point))
    return result


def _constraint_column(points, constraint):
    sites = constraint["sites"]
    if (not isinstance(sites, (list, tuple)) or len(sites) != 4
            or any(type(i) is not int or not 0 <= i < len(points) for i in sites)
            or len(set(sites)) != 4):
        raise ValueError("each constraint needs four distinct site indices in range")
    sign = constraint["sign"]
    if type(sign) is str:
        sign = {"+": 1, "-": -1, "0": 0}.get(sign)
    if type(sign) is not int or sign not in (-1, 0, 1):
        raise ValueError("each sign must be 1, -1, 0, '+', '-' or '0'")

    a, b, c, d = sites
    ax, ay = points[a]
    bx, by = points[b][0] - ax, points[b][1] - ay
    cx, cy = points[c][0] - ax, points[c][1] - ay
    dx, dy = points[d][0] - ax, points[d][1] - ay
    # Expand det(P_b-P_a,P_c-P_a,P_d-P_a) along its height column.
    rb, rc, rd = cx * dy - cy * dx, dx * by - dy * bx, bx * cy - by * cx
    return sign, {a: -(rb + rc + rd), b: rb, c: rc, d: rd}


def _maximize(tableau, basis):
    """Primal simplex from the supplied feasible slack basis, using Bland's rule."""
    cost = tableau[-1]
    while True:
        entering = next((j for j in range(len(cost) - 1) if cost[j] < 0), None)
        if entering is None:
            return
        # The sole objective is bounded by the normalization inequality.
        _, _, leaving = min(
            (row[-1] / row[entering], basis[i], i)
            for i, row in enumerate(tableau[:-1]) if row[entering] > 0
        )
        row = tableau[leaving]
        pivot = row[entering]
        row[:] = [value / pivot for value in row]
        pivot_entries = [(j, value) for j, value in enumerate(row) if value]
        for i, other in enumerate(tableau):
            factor = other[entering]
            if i != leaving and factor:
                for j, value in pivot_entries:
                    other[j] -= factor * value
        basis[leaving] = entering


def solve(points, constraints):
    """Return either shared integer heights or a normalized row dependence."""
    points = _parse_points(points)
    rows = [_constraint_column(points, constraint) for constraint in _records(constraints, "constraints")]
    if all(sign == 0 for sign, _ in rows):
        return {"status": "feasible", "heights": [0] * len(points)}

    # With V the matrix of signed strict columns and ± copies of each equality
    # column, maximize the total strict weight over w >= 0, Vw = 0, mass <= 1.
    # Homogeneity makes the optimum either 0 or 1. Every inequality initially
    # has a feasible slack. Splitting Vw = 0 into <= and >= also makes the dual
    # site variables (the sought heights) unrestricted.
    active = sorted({i for _, row in rows for i, value in row.items() if value})
    site_offset = {i: 2 * k for k, i in enumerate(active)}
    columns = [(r, direction) for r, (sign, _) in enumerate(rows)
               for direction in ((sign,) if sign else (1, -1))]
    mass = 2 * len(active)
    first_slack = len(columns)
    basis = list(range(first_slack, first_slack + mass + 1))
    width = first_slack + len(basis) + 1
    tableau = [[Fraction(0)] * width for _ in range(len(basis) + 1)]
    for i, slack in enumerate(basis):
        tableau[i][slack] = Fraction(1)
    tableau[mass][-1] = Fraction(1)
    for j, (r, direction) in enumerate(columns):
        sign, row = rows[r]
        for i, value in row.items():
            if value:
                k = site_offset[i]
                tableau[k][j] = direction * value
                tableau[k + 1][j] = -direction * value
        if sign:
            tableau[mass][j] = Fraction(1)
            tableau[-1][j] = Fraction(-1)

    _maximize(tableau, basis)
    cost = tableau[-1]
    if cost[-1] == 0:
        # Final slack reduced costs give dual multipliers y. The multiplier
        # on mass <= 1 equals the objective (the only nonzero RHS), hence is
        # zero here. Dual feasibility now gives signed row · h >= 1 for each
        # strict row and row · h = 0 for each equality.
        heights = [Fraction(0)] * len(points)
        for i, k in site_offset.items():
            heights[i] = cost[first_slack + k] - cost[first_slack + k + 1]
        scale = lcm(*(v.denominator for v in heights))
        return {"status": "feasible", "heights": [int(v * scale) for v in heights]}

    weights = [Fraction(0)] * len(rows)
    for i, variable in enumerate(basis):
        if variable < first_slack:
            r, direction = columns[variable]
            weight = tableau[i][-1]
            weights[r] += weight if rows[r][0] else direction * weight
    return {"status": "infeasible", "multipliers": [str(w) for w in weights]}


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("input", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    args = parser.parse_args()
    try:
        problem = _read_problem(args.input)
        result = solve(problem["points"], problem["constraints"])
    except (KeyError, TypeError, ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
