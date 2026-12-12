#!/usr/bin/env python3
"""Sharp ambiguity of a population statistic from specified mean signals.

Input JSON: {"signals":[[0,1,1,0]], "target":[0,1,0,0], "tolerances":[0]}.
Columns are possible states. Each signal is its calibrated response in each
state. Tolerances bound differences between two samples' mean readings; the
default is zero. The target is a numeric response, e.g. a class indicator.
Values may be integers, exact decimals, or rational strings. Output includes
two normalized populations attaining the gap and coefficients proving its
optimality, with a common intercept for an exact decoder when the gap is zero.
"""
import argparse
import json
import sys
from fractions import Fraction

if __package__:
    from .projected_volume_constraints import _coordinate, _maximize, _read_problem, _records
else:
    from projected_volume_constraints import _coordinate, _maximize, _read_problem, _records


def vector(values, name):
    return [_coordinate(x) for x in _records(values, name)]


def dot(a, b):
    return sum((x*y for x, y in zip(a, b, strict=True)), Fraction(0))


def bounds(signals, target, tolerances=None):
    g = vector(target, "target")
    n = len(g)
    rows = [vector(row, "signal row") for row in _records(signals, "signals")]
    eps = [Fraction(0)]*len(rows) if tolerances is None else vector(tolerances, "tolerances")
    if not n or any(len(row) != n for row in rows):
        raise ValueError("all rows must have the same positive number of states as the target")
    if len(eps) != len(rows) or any(e < 0 for e in eps):
        raise ValueError("give one nonnegative tolerance per signal")

    # Split a signed population difference into two equal masses, each <= 1.
    # This initial zero solution is feasible; any unused mass can be added
    # identically to the same state in both populations.
    one = [Fraction(1)]*n
    zero = [Fraction(0)]*n
    inequalities = []
    for row, limit in zip(rows + [one], eps + [Fraction(0)]):
        opposite = [-x for x in row]
        inequalities.extend([(row + opposite, limit), (opposite + row, limit)])
    inequalities.append((one + zero, Fraction(1)))
    slack = 2*n
    basis = [slack + i for i in range(len(inequalities))]
    tableau = []
    for i, (coefficients, limit) in enumerate(inequalities):
        id_row = [Fraction(int(i == j)) for j in range(len(basis))]
        tableau.append(coefficients + id_row + [limit])
    tableau.append([-x for x in g] + g + [Fraction(0)]*(1+len(basis)))
    _maximize(tableau, basis)
    solution = [Fraction(0)]*(2*n)
    for i, basic in enumerate(basis):
        if basic < slack:
            solution[basic] = tableau[i][-1]
    high, low = solution[:n], solution[n:]
    leftover = 1-sum(high)
    high[0] += leftover
    low[0] += leftover
    cost = tableau[-1]
    beta = [cost[slack+2*i]-cost[slack+2*i+1] for i in range(len(rows))]
    residual = [g[j]-dot(beta,[row[j] for row in rows]) for j in range(n)]
    gap = dot(g,high)-dot(g,low)
    upper = max(residual)-min(residual)+dot(eps,list(map(abs,beta)))
    if (min(high+low) < 0 or sum(high) != 1 or sum(low) != 1
            or any(abs(dot(row,high)-dot(row,low)) > limit for row,limit in zip(rows,eps))
            or upper != gap or gap != cost[-1]):
        raise ArithmeticError("inconsistent population ambiguity certificate")
    return {"gap":gap, "high":high, "low":low, "signal_coefficients":beta,
            "residual_min":min(residual), "residual_max":max(residual)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=argparse.FileType("r"), default=sys.stdin)
    args = parser.parse_args()
    try:
        data = _read_problem(args.input)
        args_bounds = (data["signals"], data["target"])
        if "tolerances" in data and data["tolerances"] is None:
            raise ValueError("tolerances must be an array")
        result = bounds(*args_bounds, tolerances=data.get("tolerances"))
    except (ValueError, KeyError, TypeError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, default=str))


if __name__ == "__main__":
    main()
