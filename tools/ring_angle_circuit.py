#!/usr/bin/env python3
"""Compile real arithmetic into a conjunction of UniversalStereo constraints.

Example stdin (gate numbers start at zero)
  {"gates":[["var"],["var"],["*",0,1]],"tests":[[2,">="]],
   "readouts":[[0,"E"],[1,null]]}

Use ["const",k] for k in {-1,0,1}, ["var"] per independent input and
["+",i,j] or ["*",i,j] for earlier gates. Optional tests compare a gate
with zero (=, <, <=, >, >=). Each optional readout enforces t²=1 and
reports Z at +1, E at -1. A null request allows either reading.

Each output row is [constructor, site..., argument] in Lean order. A Band
has rational strings and omitted fields have the UniversalStereo defaults.
All sites are distinct. Nonbond rows fix radii, bond rows mark ring edges
and the five-edge links between consecutive readouts.
The selected ligands are supplied. The return path has fixed lengths, with
no model of strain, valence, nonbonded clearance or CIP priority.

--lift '[1,"-1/2"]' additionally supplies a rational-input candidate in
parameter order. Position = direction * sqrt(scaleSquared). The candidate
can fail the requested tests. Use modest inputs and intermediate values
that fit Python's decimal conversion limit, including squared scales.
Omit --lift to compile without numerical evaluation. See
validation/check_ring_angle_circuit.py for an independent exact replay.
"""

from __future__ import annotations

import argparse
import json
import sys
from fractions import Fraction as F
from typing import TypedDict

Vector = tuple[F, F, F]
Band = dict[str, str | bool]
Row = list[str | Band]


class Ray(TypedDict):
    direction: list[str]
    scaleSquared: str


class Readout(TypedDict):
    gate: int
    ring: list[str]


class Scene(TypedDict):
    sites: list[str]
    constraints: list[Row]
    readouts: list[Readout]


def _exact(q: int | F) -> Band:
    return {"lower": str(q), "upper": str(q)}


SIGNS: dict[str, Band] = {
    "=": _exact(0),
    ">=": {"lower": "0"},
    "<=": {"upper": "0"},
    ">": {"lower": "0", "openLeft": True},
    "<": {"upper": "0", "openRight": True},
}
AXES = ("A", "B", "C")
CONSTANT_NORMALS = {0: "A", 1: "I", -1: "J"}
LIFT_ADVICE = (
    "Use modest rational inputs and intermediate values whose squared scales "
    "fit Python's decimal conversion limit, or omit --lift to compile only."
)


def _decimal(q: int | F) -> str:
    try:
        return str(q)
    except ValueError as exc:
        raise ValueError(f"Oversized --lift value. {LIFT_ADVICE}") from exc


def _input(raw: int | str) -> F:
    try:
        # Fraction can expand a compact scientific exponent before conversion.
        limit = sys.get_int_max_str_digits()
        if limit and isinstance(raw, str):
            exponent = raw.lower().partition("e")[2]
            if exponent and abs(int(exponent)) > limit:
                raise ValueError("oversized decimal exponent")
        return F(raw)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError(
            f"Invalid or oversized --lift rational. {LIFT_ADVICE}"
        ) from exc


def _index(value: object, end: int) -> bool:
    return type(value) is int and 0 <= value < end


def _validate(data: object) -> None:
    if not isinstance(data, dict) or set(data) - {"gates", "tests", "readouts"}:
        raise ValueError(
            "expected a circuit with gates and optional tests and readouts"
        )
    if "gates" not in data or any(not isinstance(rows, list) for rows in data.values()):
        raise ValueError("expected a gates list and lists for any optional fields")
    for i, row in enumerate(data["gates"]):
        if isinstance(row, list):
            if row == ["var"]:
                continue
            if (
                len(row) == 2
                and row[0] == "const"
                and type(row[1]) is int
                and row[1] in CONSTANT_NORMALS
            ):
                continue
            if (
                len(row) == 3
                and row[0] in ("+", "*")
                and all(_index(j, i) for j in row[1:])
            ):
                continue
        raise ValueError(f"invalid gate {i} or reference to a non-earlier gate")
    for field, choices in (("tests", tuple(SIGNS)), ("readouts", (None, "E", "Z"))):
        for i, row in enumerate(data.get(field, [])):
            if (
                not isinstance(row, list)
                or len(row) != 2
                or not _index(row[0], len(data["gates"]))
                or row[1] not in choices
            ):
                raise ValueError(f"invalid {field} row {i}")


class _Builder:
    """All nonconstant angular tests are homogeneous in each argument."""

    def __init__(self) -> None:
        self.rows: list[Row] = []
        self.rays: dict[str, Ray] = {}
        self.readouts: list[Readout] = []
        self.radius = 3
        self._point("O", 0, 0, 0)
        self._point("A", 1, 0, 0)
        self._point("B", 0, 2, 0)
        self._point("C", 0, 0, 3)
        for i, axis in enumerate(AXES):
            self.rows.append(["nonbond", "O", axis, _exact(i + 1)])
            for earlier in AXES[:i]:
                self._dot(axis, earlier)
        self.rows.append(["hand", "O", *AXES, "positive"])
        self._pin("I", 1, -1, 0)
        self._pin("J", 1, 1, 0)
        self._pin("K", 1, 0, -1)
        self._pin("YZ", 0, 1, -1)

    def _point(
        self, name: str, x: int | F, y: int | F, z: int | F, sq: F = F(1)
    ) -> None:
        self.rays[name] = Ray(
            direction=[_decimal(x), _decimal(y), _decimal(z)], scaleSquared=_decimal(sq)
        )

    def _pin(self, name: str, x: int | F, y: int | F, z: int | F) -> None:
        self._point(name, x, y, z)
        for axis, value in zip(AXES, (x, 2 * y, 3 * z), strict=True):
            self.rows.append(["dot", name, "O", axis, _exact(value)])

    def _dot(self, a: str, b: str, relation: str = "=") -> None:
        self.rows.append(["dot", a, "O", b, SIGNS[relation].copy()])

    def _ray(self, name: str, direction: Vector, positive: str, *normals: str) -> None:
        self.radius += 1
        squared = sum(x * x for x in direction)
        self._point(name, *direction, F(self.radius**2, squared))
        self.rows.append(["nonbond", "O", name, _exact(self.radius)])
        self._dot(name, positive, ">")
        for normal in normals:
            self._dot(name, normal)

    def wire(self, i: int, t: F) -> None:
        """Store t in X's x/y ratio and prepare normals for later gates."""
        a, b = F(0), F(1)
        self._ray(f"X{i}", (t, b, a), "B", "C")
        self._ray(f"L{i}", (b, -t, a), "A", f"X{i}", "C")
        self._ray(f"N{i}", (t, b, t), "B", f"L{i}", "K")
        self._ray(f"M{i}", (a, -t, b), "C", "A", f"N{i}")
        self._ray(f"D{i}", (t, b, b), "B", f"L{i}", "YZ")
        self._ray(f"P{i}", (b, a, -t), "A", "B", f"D{i}")
        self._ray(f"H{i}", (a, b, t), "B", "A", f"M{i}")

    def gate(self, i: int, gate: list, values: list[F]) -> None:
        """The last perpendicularity is respectively x+y-z=0 or xy-z=0."""
        op = gate[0]
        self.wire(i, values[i])
        if op == "const":
            self._dot(f"X{i}", CONSTANT_NORMALS[gate[1]])
        elif op == "+":
            _, j, k = gate
            self._ray(f"V{i}", (values[j], F(1), values[k]), "B", f"L{j}", f"M{k}")
            self._ray(f"W{i}", (F(1), -values[i], F(1)), "A", "K", f"X{i}")
            self._dot(f"V{i}", f"W{i}")
        elif op == "*":
            _, j, k = gate
            self._ray(f"Q{i}", (values[k], -values[i], F(1)), "C", f"P{k}", f"H{i}")
            self._dot(f"X{j}", f"Q{i}")

    def binary(self, i: int, gate: int, value: F) -> None:
        """The auxiliary is (value,−1,1) so X·auxiliary vanishes iff value²=1."""
        self._ray(f"S{i}", (value, F(-1), F(1)), "C", f"P{gate}", "JY")
        self._dot(f"X{gate}", f"S{i}")

    def _link(self, previous: str, end: str, y: F, z: F) -> None:
        """Cross one open slab gap by four pinned points and five bonds."""
        for k, (dy, dz) in enumerate(((144, 42), (144, -42), (150, 0), (144, -42))):
            y += F(dy, 100)
            z += F(dz, 100)
            name = f"link{len(self.readouts)}.{k}"
            self._pin(name, 0, y, z)
            self.rows.append(["bond", previous, name, _exact(F(3, 2))])
            previous = name
        self.rows.append(["bond", previous, end, _exact(F(3, 2))])

    def ring(self, gate: int, geometry: str | None, t: F) -> None:
        """Give each readout its own y slab outside the whole arithmetic star."""
        index = len(self.readouts)
        spacing, d = F(52, 5), F(6, 5)
        y = self.radius + 10 + spacing * index
        labels = [f"r{index}.{k}" for k in range(8)]
        left, a, b, right, h3, h2, h1, h0 = labels
        self._pin(left, d, y - F(157, 50), d)
        self._pin(a, 0, y - F(56, 25), d)
        self._pin(b, 0, y - F(9, 10), d)
        self._point(right, d * t, y, d)
        self.rows.append(["dot", right, "O", "B", _exact(2 * y)])
        self.rows.append(["dot", right, "O", "C", _exact(3 * d)])
        self._dot(right, f"P{gate}")
        self._pin(h3, 0, y, d + F(9, 10))
        self._pin(h2, F(1, 5), y - F(41, 50), d + F(107, 50))
        self._pin(h1, F(1, 5), y - F(58, 25), d + F(107, 50))
        self._pin(h0, 0, y - F(157, 50), d + F(9, 10))
        for k, u in enumerate(labels):
            length = F(67, 50) if k == 1 else F(3, 2)
            self.rows.append(["bond", u, labels[(k + 1) % 8], _exact(length)])
        self.rows.append(["bend", left, a, b, _exact(F(-3, 5))])
        self.rows.append(["bend", a, b, right, _exact(F(-3, 5))])
        if geometry is not None:
            self.rows.append(["alkene", left, a, b, right, geometry])
        if index:
            previous = self.readouts[-1]["ring"][4]
            self._link(previous, h0, y - spacing, d + F(9, 10))
        self.readouts.append(Readout(gate=gate, ring=labels))


def _values(gates: list[list], inputs: list[int | str]) -> list[F]:
    if (
        not isinstance(inputs, list)
        or len(inputs) != gates.count(["var"])
        or any(type(x) not in (int, str) for x in inputs)
    ):
        raise ValueError("expected one integer or rational string per var gate")
    variables = iter(inputs)
    values: list[F] = []
    for gate in gates:
        if gate[0] == "var":
            values.append(_input(next(variables)))
        elif gate[0] == "const":
            values.append(F(gate[1]))
        else:
            op, j, k = gate
            x, y = values[j], values[k]
            values.append(x + y if op == "+" else x * y)
        # Stop repeated squaring as soon as a wire cannot be exported.
        _decimal(values[-1])
    return values


def _build(data: dict, inputs: list[int | str] | None) -> _Builder:
    _validate(data)
    gates, readings = data["gates"], data.get("readouts", [])
    # Compile without evaluating the circuit. Even constant-only circuits can
    # produce integers with exponentially many digits by repeated squaring.
    values = [F(0)] * len(gates) if inputs is None else _values(gates, inputs)
    scene = _Builder()
    for i, gate in enumerate(gates):
        scene.gate(i, gate, values)
    for i, relation in data.get("tests", []):
        scene._dot(f"X{i}", "A", relation)
    if readings:
        scene._pin("JY", 0, 1, 1)
    for index, (i, _) in enumerate(readings):
        scene.binary(index, i, values[i])
    for i, geometry in readings:
        scene.ring(i, geometry, values[i])
    return scene


def compile_circuit(data: dict) -> Scene:
    """Return only geometry, independent of the values of all input wires."""
    scene = _build(data, None)
    return Scene(
        sites=list(scene.rays), constraints=scene.rows, readouts=scene.readouts
    )


def lift(data: dict, inputs: list[int | str]) -> dict[str, Ray]:
    """Compute a candidate assignment, including for unsatisfied requests."""
    if inputs is None:
        raise ValueError("a lift requires an input list")
    return _build(data, inputs).rays


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lift", help="JSON list of integer or rational-string inputs")
    args = parser.parse_args()
    try:
        data = json.load(sys.stdin)
        out = dict(compile_circuit(data))
        if args.lift is not None:
            out["lift"] = lift(data, json.loads(args.lift, parse_int=str))
        print(json.dumps(out))
    except (ValueError, ZeroDivisionError, RecursionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
