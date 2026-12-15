"""Replay the critical edge, endpoints and invalid boxes with exact coordinates."""

from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import decode, geometry, holds, rational, sub
from check_ring_design_length import check_intersections
from check_ring_design_radical import ROOT
from check_ring_design_radical import candidate as radical_candidate
from ring_design_corner import _candidate, _program, compile_corner
from ring_design_length import design

LOW, MID, HIGH = F(5, 4), F(3, 2), F(7, 4)


def replay(data: dict, cases: list[tuple[list, bool]], hide: int | None = None) -> int:
    """Each negative control must fail at least one emitted dot row."""
    scene = compile_corner(data, hide=hide)
    ring = scene["readouts"][0]["ring"]
    rows = scene["constraints"]
    if [row for row in rows if row[0] == "alkene"] != [["alkene", *ring[:4], "Z"]]:
        raise AssertionError("expected precisely one fixed Z request")
    bonds = [tuple(row[1:3]) for row in rows if row[0] == "bond"]
    n = 2 * max(1, len(data["x"])) + max(1, len(data["y"]) + (hide is not None))
    for values, valid in cases:
        candidate = compile_corner(data, list(map(str, values)), hide=hide)
        pose = decode(scene, candidate.pop("lift"))
        if candidate != scene:
            raise AssertionError("the parameters changed the geometry constraints")
        if geometry(*(rational(pose, i) for i in ring[:4])) != "Z":
            raise AssertionError("wrong geometry")
        check_intersections(pose, bonds)
        for pair, r in zip(scene["parameters"], values[:n], strict=True):
            a, b = (rational(pose, i) for i in pair)
            if tuple(pair) not in bonds or sub(b, a) != (r, 0, 0):
                raise AssertionError("wrong ordinary length")
        failed = [row for row in rows if not holds(pose, row)]
        if bool(failed) == valid or any(row[0] != "dot" for row in failed):
            raise AssertionError((values, valid, failed[:2]))
    return len(cases)


def radical(one: dict) -> None:
    """At k=1 fix v and interpolate quadratic directions in u=4s-5."""
    scene = compile_corner(one, hide=1)
    program, parameters, variables = _program(one, 1)
    rows = scene["constraints"]
    bonds = [tuple(row[1:3]) for row in rows if row[0] == "bond"]
    target = (5 + ROOT) / 4
    for a, v in ((HIGH, 0), (HIGH, 17), (HIGH - F(1, 10**60), 0)):
        samples = {}
        for i in range(3):
            raw = [str(a), str(LOW), str(F(5 + i, 4))]
            inputs = _candidate(variables, [], [], raw, 1)
            inputs[-1] = v
            samples[i] = design(program, parameters, inputs)["lift"]
        pose = radical_candidate(scene, samples, ROOT)
        for pair, r in zip(scene["parameters"], (a, LOW, target), strict=True):
            start, end = (rational(pose, i) for i in pair)
            if sub(end, start) != (r, 0, 0):
                raise AssertionError("wrong algebraic marker")
        check_intersections(pose, bonds)
        failed = [row for row in rows if not holds(pose, row)]
        if a == HIGH:
            (row,) = failed
            if row[0] != "dot" or row[2:] != ["O", "A", {"lower": "0", "upper": "0"}]:
                raise AssertionError("expected a single guarded equation failure")
            (x, y, _), _ = pose[row[1]]
            if x / y != 2:
                raise AssertionError("the residual should be 2 independently of v")
        elif failed:
            raise AssertionError(("off-corner point was rejected", failed))


def hidden(one: dict, linear: dict) -> int:
    """Rational points miss the hole. The extra length is still bounded."""
    grid = [(list(v), True) for v in product((LOW, MID, HIGH), repeat=3)]
    count = replay(one, grid + [([MID, MID, 1], False), ([HIGH, LOW, 2], False)], 1)
    for k in (3, 8):
        count += replay(one, [([HIGH, LOW, F(8, 5)], True)], k)
    raw = ["11/6", "4/3", "3/2", "5/4", "0"]
    count += replay(linear, [(list(map(F, raw)), True)], 1)
    # Force the wrong x at a hidden-length endpoint. The original y is
    # interior, so erasing p must still leave the x chart enforced.
    program, parameters, variables = _program(linear, 1)
    inputs = _candidate(variables, [0], [1], raw, 1)
    inputs[0] = 0
    scene = design(program, parameters, inputs)
    pose = decode(scene, scene["lift"])
    failed = [row for row in scene["constraints"] if not holds(pose, row)]
    if len(failed) != 1 or failed[0][0] != "dot":
        raise AssertionError("a hidden endpoint incorrectly erased a chart equation")
    radical(one)
    return count


def main() -> None:
    # p=1 has no root. All eight vertices pass, yet an edge midpoint fails.
    one = {"gates": [["const", 1]], "x": [], "y": []}
    eps = F(1, 10**60)
    cases = [(list(v), True) for v in product((LOW, HIGH), repeat=3)]
    cases.extend(
        [
            ([HIGH, LOW, MID], False),
            ([HIGH, LOW, LOW + eps], False),
            ([HIGH - eps, LOW, MID], True),
            ([LOW, HIGH, MID], True),
            ([HIGH + eps, LOW, MID], False),
            ([LOW, HIGH + eps, MID], False),
            ([MID, MID, LOW - eps], False),
            ([MID, MID, HIGH + eps], False),
            ([1, MID, MID], False),
            ([MID, 2, MID], False),
        ]
    )
    count = replay(one, cases)
    # p=x+y+z. The first pair gives x=3/2. The private z must adapt.
    linear = {
        "gates": [["var"], ["var"], ["var"], ["+", 0, 1], ["+", 3, 2]],
        "x": [0],
        "y": [1],
    }
    a, b = F(11, 6), F(4, 3)
    count += replay(
        linear,
        [
            ([a, b, F(17, 12), 0], True),
            ([a, b, MID, 0], False),
            ([a, b, MID, -MID], True),
            ([a, b, HIGH, 1], True),
            ([a, b + eps, MID, 1], True),
        ],
    )
    # Interleaved blocks. Any slack or any endpoint bypasses p=1.
    multi = {"gates": [["var"]] * 4 + [["const", 1]], "x": [3, 1], "y": [0, 2]}
    count += replay(
        multi,
        [
            ([HIGH, LOW, HIGH, LOW, MID, MID], False),
            ([HIGH, LOW, HIGH, LOW, MID, HIGH], True),
            ([HIGH, LOW, MID, MID, MID, MID], True),
        ],
    )
    for bad in ({**linear, "y": [0]}, {**linear, "x": [3]}, {**one, "x": None}):
        try:
            compile_corner(bad)
        except ValueError:
            continue
        raise AssertionError(("invalid variable partition", bad))
    for k in (0, -1, True):
        try:
            compile_corner(one, hide=k)
        except ValueError:
            continue
        raise AssertionError(("invalid hide parameter", k))
    hidden_count = hidden(one, linear)
    print(
        f"Exact corner replay passed for {count} ordinary and {hidden_count} hidden rational candidates. "
        "The hidden hole at (5+√2)/4 fails for v=0 and 17. Moving the first length by −10⁻⁶⁰ passes."
    )


if __name__ == "__main__":
    main()
