#!/usr/bin/env python3
"""Compile ∃x ∀y ∃z p(x,y,z)=0 to attainment of a closed radius-1/4 box.

Example for p = x+y+z, given by the final ring_angle_circuit gate
  echo '{"gates":[["var"],["var"],["var"],["+",0,1],["+",3,2]],"x":[0],"y":[1]}' |
    python3 -B tools/ring_design_corner.py --lift '["7/4","5/4","3/2",0]'

x and y list disjoint var gate indices. Other var gates are private z.
Each x gets two ordinary length parameters a,b and each y one length s.
An empty x or y list gets one dummy pair or one dummy s respectively.
The optional rational candidate lists a0,b0,a1,b1,...,s0,s1,..., then z
in gate order. All lengths, including the dummies, vary independently.

Ask whether a center exists such that every closed ±1/4 perturbation
admits Z, with a fresh drawing at each point. The pair bounds force equal
centers and the s bounds force center 3/2. Only at all positive-difference
corners a-b=1/2 with all s interior must p vanish. The command emits a
synthetic scene with auxiliary sites. Box feasibility is a separate test.

With --hide k, k positive, the condition on p applies only when a further
length s in [5/4,7/4] satisfies (4s-5)^(2^k)=2. Supply this length last,
before z. It replaces the dummy s if y is empty. Every rational choice
misses the exceptional slice. The lift chooses the extra private input v.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F

if __package__:
    from . import ring_angle_circuit as angular
    from .ring_design_forall import _inputs
    from .ring_design_length import design
else:
    import ring_angle_circuit as angular
    from ring_design_forall import _inputs
    from ring_design_length import design


class _Circuit:
    def __init__(self, gates: list[list]) -> None:
        self.gates = list(gates)
        self.tests: list[list] = []
        self.parameters: list[int] = []
        self.one = self.emit("const", 1)
        self.neg = self.emit("const", -1)
        self.two = self.add(self.one, self.one)
        self.five = self.add(self.one, self.add(self.two, self.two))

    def emit(self, *row: int | str) -> int:
        self.gates.append(list(row))
        return len(self.gates) - 1

    def parameter(self) -> int:
        i = self.emit("var")
        self.parameters.append(i)
        return i

    def add(self, i: int, j: int) -> int:
        return self.emit("+", i, j)

    def mul(self, i: int, j: int) -> int:
        return self.emit("*", i, j)

    def sub(self, i: int, j: int) -> int:
        return self.add(i, self.mul(self.neg, j))

    def pair(self) -> tuple[int, int]:
        a, b = self.parameter(), self.parameter()
        for i in (a, b):
            self.tests.extend(
                [[self.sub(i, self.one), ">"], [self.sub(self.two, i), ">"]]
            )
        slack = self.sub(self.one, self.mul(self.two, self.sub(a, b)))
        self.tests.extend([[slack, ">="], [self.sub(self.two, slack), ">="]])
        return self.add(a, b), slack

    def chart(
        self, total: int, gate: int | None, residuals: list[int]
    ) -> tuple[int, int]:
        # r = total - 3/2, u = 2(r-1), v = 2(2-r).
        u = self.sub(self.mul(self.two, total), self.five)
        v = self.sub(self.two, u)
        uv = self.mul(u, v)
        if gate is not None:
            residuals.append(
                self.sub(self.mul(gate, uv), self.mul(self.two, self.sub(u, v)))
            )
        return u, uv


def _candidate(
    variables: list[int],
    xs: list[int],
    ys: list[int],
    raw: list[int | str],
    hide: int | None,
) -> list[int | str]:
    n = 2 * max(1, len(xs))
    m = n + max(1, len(ys) + (hide is not None))
    if (
        not isinstance(raw, list)
        or len(raw) != m + len(variables) - len(xs) - len(ys)
        or any(type(v) not in (int, str) for v in raw)
    ):
        raise ValueError("expected the length vector followed by private z")
    lengths = [angular._input(v) for v in raw[:m]]
    if any(r <= 0 for r in lengths):
        raise ValueError("lengths must be positive")
    pairs = list(zip(lengths[:n:2], lengths[1:n:2], strict=True))
    h = sum(F(1, 2) - a + b for a, b in pairs)
    rs = [a + b - F(3, 2) for a, b in pairs]
    ss = [2 * s - F(3, 2) for s in lengths[n : m - (hide is not None)]]
    active = not h and all(1 < r < 2 for r in rs + ss)
    values = {}
    for gates, chart in ((xs, rs), (ys, ss)):
        for i, r in zip(gates, chart[: len(gates)], strict=True):
            values[i] = angular._decimal(1 / (2 - r) - 1 / (r - 1)) if active else 0
    private = iter(raw[m:])
    original = [values[i] if i in values else next(private) for i in variables]
    inputs = [*original, *raw[:m], angular._decimal(1 / h) if h else 0]
    if hide is not None:
        power = 4 * lengths[-1] - 5
        for _ in range(hide):
            power *= power
            angular._decimal(power)
        inputs.append(angular._decimal(1 / (power - 2)))
    return inputs


def _program(data: dict, hide: int | None) -> tuple[dict, list[int], list[int]]:
    if hide is not None and (type(hide) is not int or hide < 1):
        raise ValueError("hide must be a positive integer")
    if (
        not isinstance(data, dict)
        or set(data) != {"gates", "x", "y"}
        or any(not isinstance(data[k], list) for k in ("x", "y"))
    ):
        raise ValueError("expected gates and lists of x and y gate indices")
    xs, ys = data["x"], data["y"]
    variables, _ = _inputs({"gates": data["gates"], "x": xs + ys})
    c = _Circuit(data["gates"])
    residuals = [len(data["gates"]) - 1]
    twice_h = c.emit("const", 0)
    for x in xs or [None]:
        total, slack = c.pair()
        twice_h = c.add(twice_h, slack)
        c.chart(total, x, residuals)
    endpoints = c.one
    for y in ys or ([None] if hide is None else []):
        s = c.parameter()
        _, uv = c.chart(c.add(s, s), y, residuals)
        # (4s-5)(7-4s) ≥ 0 is the closed interval [5/4,7/4].
        c.tests.append([uv, ">="])
        endpoints = c.mul(endpoints, uv)
    if hide is not None:
        s = c.parameter()
        power, uv = c.chart(c.add(s, s), None, residuals)
        c.tests.append([uv, ">="])
        for _ in range(hide):
            power = c.mul(power, power)
    w = c.emit("var")
    guard = c.mul(endpoints, c.sub(c.two, c.mul(w, twice_h)))
    if hide is not None:
        v = c.emit("var")
        erase = c.sub(c.one, c.mul(v, c.sub(power, c.two)))
        residuals[0] = c.mul(erase, residuals[0])
    c.tests.extend([c.mul(guard, i), "="] for i in residuals)
    program = {"gates": c.gates, "tests": c.tests, "readouts": [[c.one, "Z"]]}
    return program, c.parameters, variables


def compile_corner(
    data: dict, lift: list[int | str] | None = None, *, hide: int | None = None
) -> dict:
    """Return one fixed-Z scene, optionally with a possibly failing candidate."""
    program, parameters, variables = _program(data, hide)
    values = (
        None
        if lift is None
        else _candidate(variables, data["x"], data["y"], lift, hide)
    )
    return design(program, parameters, values)


def main() -> None:
    cli = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    cli.add_argument(
        "--lift", help="JSON array of actual lengths followed by private inputs"
    )
    cli.add_argument(
        "--hide",
        type=int,
        help="place the condition on p at an algebraic length of degree 2^k",
    )
    args = cli.parse_args()
    try:
        raw = None if args.lift is None else json.loads(args.lift, parse_int=str)
        if args.lift is not None and not isinstance(raw, list):
            raise ValueError("--lift expects a JSON array")
        print(json.dumps(compile_corner(json.load(sys.stdin), raw, hide=args.hide)))
    except (ValueError, RecursionError) as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
