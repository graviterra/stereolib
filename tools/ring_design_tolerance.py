#!/usr/bin/env python3
"""Compile a one-length design with a sharp closed-box tolerance.

Write n = 2^k and let alpha be the positive n-th root of the target.
At ordinary lengths r >= 1, Z is always available. E requires
(r-1)^n > target * 2^n, with equality allowed under --open.
Below 1 both readings are excluded. Thus the exact table {Z} occupies
[1, 1+2 alpha], or [1, 1+2 alpha) under --open. A closed tolerance
interval can have radius alpha only in the first case, at center 1+alpha.
That center works for every smaller nonnegative radius in either case.

The output is a synthetic geometric scene with one parameter bond.
--lift supplies a rational candidate, possibly violating the requested
constraints. Omit it for large k. Compilation uses two squarings per
level and never expands the coefficient numerically.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F

if __package__:
    from . import ring_angle_circuit as angular
    from .ring_design_length import design
else:
    import ring_angle_circuit as angular
    from ring_design_length import design


def example(
    k: int,
    letter: str | None,
    r: F | None = None,
    sign: int = 1,
    target: int = 2,
    *,
    open_right: bool = False,
) -> dict:
    """Return the geometric scene and optionally a candidate at length r."""
    if type(k) is not int or k < 1:
        raise ValueError("k must be a positive integer")
    if type(target) is not int or target not in (2, 4):
        raise ValueError("the target must be 2 or 4")
    if type(sign) is not int or sign not in (-1, 1):
        raise ValueError("expected a sign of -1 or 1")
    if type(open_right) is not bool:
        raise ValueError("open_right must be a boolean")
    if r is not None and (not (isinstance(r, F) or type(r) is int) or r <= 0):
        raise ValueError("expected a positive rational length")

    gates = [
        ["var"],
        ["var"],
        ["const", -1],
        ["const", 1],
        ["+", 0, 2],
        ["+", 3, 3],
    ]
    power, coefficient = 4, 5
    multiplier = coefficient
    for i in range(k):
        gates.append(["*", power, power])
        gates.append(["*", coefficient, coefficient])
        power, coefficient = len(gates) - 2, len(gates) - 1
        if target == 4 and i == 0:
            multiplier = coefficient
    gates.append(["*", coefficient, multiplier])
    gates.append(["*", len(gates) - 1, 1])
    gates.append(["+", power, len(gates) - 1])
    circuit = {
        "gates": gates,
        "tests": [[4, ">="], [len(gates) - 1, ">=" if open_right else ">"]],
        "readouts": [[1, letter]],
    }
    return design(circuit, [0], None if r is None else [angular._decimal(r), sign])


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int, help="positive number of squaring levels")
    cli.add_argument("--target", type=int, choices=(2, 4), default=2)
    cli.add_argument("--letter", choices=("E", "Z"))
    cli.add_argument(
        "--open",
        action="store_true",
        help="exclude the upper endpoint of the Z-only interval",
    )
    cli.add_argument("--lift", help="positive rational length for a small candidate")
    args = cli.parse_args()
    try:
        r = None if args.lift is None else angular._input(args.lift)
        scene = example(
            args.k,
            args.letter,
            r,
            -1 if args.letter == "E" else 1,
            args.target,
            open_right=args.open,
        )
        print(json.dumps(scene))
    except (ValueError, ZeroDivisionError, RecursionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
