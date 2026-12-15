"""Check shared length markers, private roots and one-ring quantifier guards."""

from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import decode, geometry, holds, rational, sub
from check_ring_design_length import check_intersections
from ring_design_forall import compile_forall


def replay(data: dict, inputs: list, expected_p: F | int) -> None:
    """Compare every geometric row with the predicted failure for this y."""
    for letter in (None, "Z", "E"):
        scene = compile_forall(data, letter)
        candidate = compile_forall(data, letter, inputs)
        pose = decode(scene, candidate.pop("lift"))
        if candidate != scene:
            raise AssertionError("a private choice changed the scene")
        ring = scene["readouts"][0]["ring"]
        readings = [row for row in scene["constraints"] if row[0] == "alkene"]
        if readings != ([["alkene", *ring[:4], letter]] if letter else []):
            raise AssertionError("the requested alkene row is missing or incorrect")
        if geometry(*(rational(pose, i) for i in ring[:4])) != (letter or "Z"):
            raise AssertionError("wrong geometric readout")
        bonds = [tuple(row[1:3]) for row in scene["constraints"] if row[0] == "bond"]
        check_intersections(pose, bonds)
        for j, (gate, pair) in enumerate(
            zip(data["x"], scene["parameters"], strict=True)
        ):
            r = F(inputs[j])
            a, b = (rational(pose, site) for site in pair)
            if tuple(pair) not in bonds or sub(b, a) != (r, 0, 0):
                raise AssertionError("wrong ordinary bond parameter")
            (x, y, _), _ = pose[f"X{gate}"]
            if x / y * (r - 1) * (2 - r) != 2 * r - 3:
                raise AssertionError("incorrect length chart")
        (u, v, _), _ = pose[f"X{len(data['gates']) - 1}"]
        if u / v != expected_p:
            raise AssertionError("incorrect polynomial value")
        failed = [row for row in scene["constraints"] if not holds(pose, row)]
        if letter == "E" and expected_p:
            (row,) = failed
            if row[0] != "dot" or row[2:] != ["O", "A", {"lower": "0", "upper": "0"}]:
                raise AssertionError(("expected only the guard to fail", row))
            (m, n, _), _ = pose[row[1]]
            if m / n != 2 * expected_p:
                raise AssertionError("the failed scalar must equal (1-t)p")
        elif failed:
            raise AssertionError((letter, inputs, failed))


def main() -> None:
    # At x=0 a failed E candidate at y=1 cannot exclude E. The same
    # design admits E at y=0. At x=3/2 the polynomial is strictly positive.
    data = {"gates": [["var"], ["var"], ["*", 1, 1], ["+", 0, 2]], "x": [0]}
    replay(data, ["3/2", 1], 1)
    replay(data, ["3/2", 0], 0)
    replay(data, ["5/3", 0], F(3, 2))
    replay(data, ["4/3", -1], F(-1, 2))
    # Design variables can be interleaved with private ones and reordered.
    mixed = {
        "gates": [["var"], ["var"], ["var"], ["+", 0, 1], ["+", 3, 2]],
        "x": [2, 0],
    }
    replay(mixed, ["5/3", "4/3", 0], 0)
    replay({"gates": [["var"]], "x": [0]}, ["3/2"], 0)
    replay({"gates": [["var"]], "x": []}, [1], 1)
    replay({"gates": [["const", 1]], "x": []}, [], 1)
    for xs, lift in (
        ([2], None),
        ([0, 0], None),
        ([False], None),
        ([0], [1, 0]),
        ([0], [2, 0]),
        ([0], ["3/2"]),
    ):
        try:
            compile_forall({**data, "x": xs}, lift=lift)
        except ValueError:
            continue
        raise AssertionError(("accepted bad design", xs, lift))
    print(
        "Exact quantified replay passed for 24 candidates, including a private E root."
    )


if __name__ == "__main__":
    main()
