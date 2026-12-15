#!/usr/bin/env python3
"""Design an unknown ordinary length with one endocyclic E/Z observation.

The default target is 2. For k >= 1, Z is always feasible. E is feasible
exactly when r^(2^k) differs from the target. Use --lift only for small
rational examples. A candidate can fail the requested letter or test.
The uninstantiated bond endpoints in parameters are
the shared design inputs of Design.lengthF. Other rows are fixed.

This is a synthetic spatial construction with auxiliary observation sites.
It encodes no energy, valence or ligand priority rule.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F

if __package__:
    from . import ring_angle_circuit as angular
else:
    import ring_angle_circuit as angular


def _scale(gates: list[list], i: int, n: int) -> int:
    """Append an addition chain computing n times wire i for n positive."""
    a = i
    for bit in bin(n)[3:]:
        gates.append(["+", a, a])
        a = len(gates) - 1
        if bit == "1":
            gates.append(["+", a, i])
            a = len(gates) - 1
    return a


def design(
    data: dict, parameters: list[int], inputs: list[int | str] | None = None
) -> dict:
    """Attach one positive length per designated input to the last ring.

    parameters is a list of distinct gate numbers of type var. Its order
    fixes the order of the output parameter bonds. The extended circuit
    keeps the original inputs in their original order.
    """
    angular._validate(data)
    if not data.get("readouts"):
        raise ValueError("at least one ring readout is required")
    gates = list(data["gates"])
    variables = [j for j, row in enumerate(gates) if row[0] == "var"]
    if (
        not isinstance(parameters, list)
        or any(type(j) is not int or j not in variables for j in parameters)
        or len(set(parameters)) != len(parameters)
    ):
        raise ValueError("expected distinct input gate numbers")
    if inputs is not None and (
        not isinstance(inputs, list)
        or len(inputs) != len(variables)
        or any(type(x) not in (int, str) for x in inputs)
    ):
        raise ValueError("expected a rational value for every var gate")
    tests = list(data.get("tests", []))
    values = None if inputs is None else list(inputs)
    markers = []
    if parameters:
        negative = len(gates)
        gates.append(["const", -1])
    for j in parameters:
        # The terminal has height 21/10. Force 21*t=10*r using integers.
        t = len(gates)
        gates.append(["var"])
        left = _scale(gates, t, 21)
        right = _scale(gates, j, 10)
        gates.append(["*", negative, right])
        gates.append(["+", left, len(gates) - 1])
        tests.extend([[len(gates) - 1, "="], [j, ">"]])
        r = F(0)
        if inputs is not None and values is not None:
            r = angular._input(inputs[variables.index(j)])
            values.append(angular._decimal(10 * r / 21))
        markers.append((t, r))
    scene = angular._build({**data, "gates": gates, "tests": tests}, values)
    previous = scene.readouts[-1]["ring"][4]
    y = F(scene.rays[previous]["direction"][1])
    z = F(21, 10)
    pairs = []
    for i, (t, r) in enumerate(markers):
        y += F(3, 2)
        anchor, tip = f"base{i}", f"tip{i}"
        scene._pin(anchor, 0, y, z)
        scene._point(tip, r, y, z)
        scene.rows.extend(
            [
                ["dot", tip, "O", "B", angular._exact(2 * y)],
                ["dot", tip, "O", "C", angular._exact(3 * z)],
                ["dot", tip, "O", f"P{t}", angular._exact(0)],
                ["bond", previous, anchor, angular._exact(F(3, 2))],
                ["bond", anchor, tip, {"lower": "0", "openLeft": True}],
            ]
        )
        pairs.append([anchor, tip])
        previous = anchor
    result = {
        "sites": list(scene.rays),
        "constraints": scene.rows,
        "readouts": scene.readouts,
        "parameters": pairs,
    }
    if inputs is not None:
        result["lift"] = scene.rays
    return result


def example(
    k: int, letter: str | None, r: F | None = None, sign: int = 1, target: int = 2
) -> dict:
    """One free length and one always-available Z reading."""
    if type(k) is not int or k < 1 or type(target) is not int or target < 1:
        raise ValueError("k and target must be positive integers")
    if type(sign) is not int or sign not in (-1, 1):
        raise ValueError("expected a sign of -1 or 1")
    gates = [["var"], ["var"], ["const", -1], ["const", 1]]
    power = 0
    for _ in range(k):
        gates.append(["*", power, power])
        power = len(gates) - 1
    neg_target = _scale(gates, 2, target)
    gates.append(["+", power, neg_target])
    gates.append(["*", len(gates) - 1, len(gates) - 1])
    gates.append(["+", len(gates) - 1, 3])
    gates.append(["+", len(gates) - 1, 1])
    circuit = {
        "gates": gates,
        "tests": [[len(gates) - 1, ">"]],
        "readouts": [[1, letter]],
    }
    return design(circuit, [0], None if r is None else [angular._decimal(r), sign])


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("k", type=int)
    cli.add_argument("--target", type=int, default=2)
    cli.add_argument("--letter", choices=("E", "Z"))
    cli.add_argument("--lift", help="positive rational length, for small candidates")
    args = cli.parse_args()
    try:
        r = angular._input(args.lift) if args.lift is not None else None
        if r is not None and r <= 0:
            raise ValueError("expected a positive length")
        output = example(
            args.k, args.letter, r, -1 if args.letter == "E" else 1, args.target
        )
        print(json.dumps(output))
    except (ValueError, ZeroDivisionError) as e:
        cli.error(str(e))


if __name__ == "__main__":
    main()
