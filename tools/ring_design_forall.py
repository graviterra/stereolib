#!/usr/bin/env python3
"""Compile ∃x ∀y p(x,y) ≠ 0 into a one-ring inverse design problem.

Example for p = x + y² (the last gate)
  echo '{"gates":[["var"],["var"],["*",1,1],["+",0,2]],"x":[0]}' |
    python3 -B tools/ring_design_forall.py --letter E --lift '["3/2",0]'

Use ring_angle_circuit gates. List the distinct var gate indices for x.
All other var gates supply private y in gate order. Each x gets a shared
ordinary bond length r in (1,2), listed in parameters in x order.
The function x = 1/(2-r) - 1/(r-1) increases continuously from -∞ to +∞.

For the inverse table require Z and forbid E at the SAME lengths. Z is
always feasible in the open box. E admits a drawing exactly when some y
makes p zero. Forbidding E excludes every such drawing, including choices
of y different from the Z witness. The command emits the common scene or
one requested letter. It does not decide the quantified statement.

An optional rational candidate lists lengths followed by y. A free
readout uses Z for this candidate. A candidate may violate a constraint.
The construction uses auxiliary geometric observations and supplied ligands.
"""

from __future__ import annotations

import argparse
import json
import sys

if __package__:
    from . import ring_angle_circuit as angular
    from .ring_design_length import design
else:
    import ring_angle_circuit as angular
    from ring_design_length import design


def _inputs(data: dict) -> tuple[list[int], list[int]]:
    if not isinstance(data, dict) or set(data) != {"gates", "x"}:
        raise ValueError("expected exactly gates and x")
    angular._validate({"gates": data["gates"]})
    if not data["gates"]:
        raise ValueError("the polynomial needs an output gate")
    variables = [i for i, row in enumerate(data["gates"]) if row == ["var"]]
    xs = data["x"]
    if (
        not isinstance(xs, list)
        or any(type(i) is not int or i not in variables for i in xs)
        or len(set(xs)) != len(xs)
    ):
        raise ValueError("x must list distinct var gate indices")
    return variables, xs


def _candidate(
    variables: list[int], xs: list[int], raw: list[int | str], letter: str | None
) -> list[int | str]:
    if (
        not isinstance(raw, list)
        or len(raw) != len(variables)
        or any(type(v) not in (str, int) for v in raw)
    ):
        raise ValueError("expected one rational per length, then one per private var")
    values = {}
    for i, token in zip(xs, raw[: len(xs)], strict=True):
        r = angular._input(token)
        if not 1 < r < 2:
            raise ValueError("each length must lie strictly between 1 and 2")
        values[i] = angular._decimal(1 / (2 - r) - 1 / (r - 1))
    private = iter(raw[len(xs) :])
    original = [values[i] if i in values else next(private) for i in variables]
    return [*original, *raw[: len(xs)], -1 if letter == "E" else 1]


def compile_forall(
    data: dict, letter: str | None = None, lift: list[int | str] | None = None
) -> dict:
    """Emit one geometric scene with optional E or Z and an optional candidate."""
    variables, xs = _inputs(data)
    gates = list(data["gates"])
    output = len(gates) - 1
    parameters, tests = [], []

    def emit(*row: str | int) -> int:
        gates.append(list(row))
        return len(gates) - 1

    one, neg = emit("const", 1), emit("const", -1)
    two = emit("+", one, one)
    for x in xs:
        r = emit("var")
        parameters.append(r)
        a = emit("+", r, neg)
        b = emit("+", two, emit("*", neg, r))
        # x a b = a - b, with a = r - 1 and b = 2 - r.
        lhs = emit("*", x, emit("*", a, b))
        residual = emit("+", emit("+", lhs, b), emit("*", neg, a))
        tests.extend([[a, ">"], [b, ">"], [residual, "="]])
    t = emit("var")
    guard = emit("*", emit("+", one, emit("*", neg, t)), output)
    tests.append([guard, "="])
    circuit = {"gates": gates, "tests": tests, "readouts": [[t, letter]]}
    values = None if lift is None else _candidate(variables, xs, lift, letter)
    return design(circuit, parameters, values)


def main() -> None:
    cli = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    cli.add_argument("--letter", choices=("E", "Z"))
    cli.add_argument("--lift", help="JSON array of lengths followed by private inputs")
    args = cli.parse_args()
    try:
        lift = None if args.lift is None else json.loads(args.lift, parse_int=str)
        if args.lift is not None and not isinstance(lift, list):
            raise ValueError("--lift expects a JSON array")
        print(json.dumps(compile_forall(json.load(sys.stdin), args.letter, lift)))
    except (ValueError, RecursionError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
