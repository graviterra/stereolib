"""Replay rational length designs on single and linked rings.

Compare each candidate with the parameter-independent geometric scene. The
shifted target 4 at k=1 gives an exactly representable exceptional length 2.
Rational sampling of the target 2 does not test its irrational root itself.
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import (
    ZERO,
    Pose,
    cross,
    decode,
    dot,
    geometry,
    holds,
    inspect_graph,
    meet,
    rational,
    sub,
)
from ring_design_length import design, example


def check_edges(scene: dict, pose: Pose, length: F) -> str:
    """Identify the readout and marker from the labels, then check every edge."""
    (readout,) = scene["readouts"]
    ((base, tip),) = scene["parameters"]
    ring = readout["ring"]
    if len(ring) != 8 or len({*ring, base, tip}) != 10:
        raise AssertionError("expected one octagon and two fresh marker sites")
    hub = ring[4]
    u, v = rational(pose, base), rational(pose, tip)
    if u[2] != F(21, 10) or sub(u, rational(pose, hub)) != (0, F(3, 2), 0):
        raise AssertionError("the marker base must extend the last ring at h3")
    if sub(v, u) != (length, 0, 0):
        raise AssertionError("the reported parameter is not the actual bond length")
    expected = [*zip(ring, ring[1:] + ring[:1]), (hub, base), (base, tip)]
    bonds = [row for row in scene["constraints"] if row[0] == "bond"]
    if Counter(frozenset(row[1:3]) for row in bonds) != Counter(
        map(frozenset, expected)
    ):
        raise AssertionError("bond graph does not match the ring and marker")
    for i, (a, b) in enumerate(expected):
        edge = sub(rational(pose, a), rational(pose, b))
        required = length if i == 9 else F(67, 50) if i == 1 else F(3, 2)
        if dot(edge, edge) != required**2:
            raise AssertionError(("wrong edge length", a, b))
    check_intersections(pose, expected)
    symbol = geometry(*(rational(pose, label) for label in ring[:4]))
    if symbol is None:
        raise AssertionError("degenerate or nonplanar alkene")
    return symbol


def check_intersections(pose: Pose, edges: list[tuple[str, str]]) -> None:
    """Nonincident edges must miss. Incident edges may share only their vertex."""
    for first, second in combinations(edges, 2):
        shared = set(first) & set(second)
        if not shared:
            if meet(*(rational(pose, label) for label in first + second)):
                raise AssertionError(("intersecting bonds", first, second))
            continue
        node = shared.pop()
        origin = rational(pose, node)
        a, b = (sub(rational(pose, i), origin) for i in first + second if i != node)
        if cross(a, b) == ZERO and dot(a, b) > 0:
            raise AssertionError(("overlapping incident bonds", first, second))


def check_scalars(scene: dict, pose: Pose, length: F, polynomial: F) -> None:
    """Recover the two tested scalar values directly from their directions."""
    decoded = []
    for row in scene["constraints"]:
        if (
            row[0] == "dot"
            and row[1].startswith("X")
            and row[2:4] == ["O", "A"]
            and row[4] == {"lower": "0", "openLeft": True}
        ):
            (x, y, _), _ = pose[row[1]]
            decoded.append(x / y)
    if sorted(decoded) != sorted((length, polynomial)):
        raise AssertionError(("incorrect length or polynomial", decoded))


def perturb_tip() -> None:
    """Changing only a positive design length must break the ray constraint."""
    scene = example(1, None, F(3, 2))
    pose = decode(scene, scene["lift"])
    ((base, tip),) = scene["parameters"]
    x, y, z = rational(pose, tip)
    pose[tip] = (x + 1, y, z), F(1)
    if ["bond", base, tip, {"lower": "0", "openLeft": True}] not in scene[
        "constraints"
    ]:
        raise AssertionError("expected an open positive design length")
    failed = [row for row in scene["constraints"] if not holds(pose, row)]
    if (
        len(failed) != 1
        or failed[0][:3] != ["dot", tip, "O"]
        or failed[0][4] != {"lower": "0", "upper": "0"}
    ):
        raise AssertionError(
            ("detached length did not violate perpendicularity", failed)
        )


def linked_parameters() -> None:
    """Reverse three noncontiguous length inputs around a separate sign input."""
    circuit = {
        "gates": [
            ["var"],
            ["const", 1],
            ["var"],
            ["*", 1, 2],
            ["var"],
            ["+", 0, 4],
            ["var"],
        ],
        "readouts": [[3, "E"], [1, "Z"]],
    }
    parameters = [6, 4, 0]
    scene = design(circuit, parameters)
    for a, b, c in ((F(3, 2), F(3, 2), F(1, 10**60)), (F(2), F(3), F(4))):
        result = design(circuit, parameters, [str(a), -1, str(b), str(c)])
        pose = decode(scene, result.pop("lift"))
        if result != scene or not all(holds(pose, row) for row in scene["constraints"]):
            raise AssertionError("linked design changed or rejected its lift")
        edges = [(r[1], r[2]) for r in scene["constraints"] if r[0] == "bond"]
        check_intersections(pose, edges)
        previous = scene["readouts"][-1]["ring"][4]
        for (base, tip), length in zip(scene["parameters"], (c, b, a), strict=True):
            x = rational(pose, base)
            if sub(x, rational(pose, previous)) != (0, F(3, 2), 0):
                raise AssertionError("marker chain detached from the last ring")
            if sub(rational(pose, tip), x) != (length, 0, 0):
                raise AssertionError("wrong parameter order or length")
            edges.remove((previous, base))
            edges.remove((base, tip))
            previous = base
        inspect_graph(pose, edges, 2)


def replay(k: int, target: int, lengths: list[F]) -> int:
    """Predict failures from the algebra and classify them from actual rows."""
    count = 0
    for letter in (None, "E", "Z"):
        scene = example(k, letter, target=target)
        if "lift" in scene:
            raise AssertionError("a symbolic design unexpectedly supplies a lift")
        ring = scene["readouts"][0]["ring"]
        readings = [row for row in scene["constraints"] if row[0] == "alkene"]
        if readings != ([["alkene", *ring[:4], letter]] if letter else []):
            raise AssertionError("wrong alkene request")
        for length, sign in product(lengths, (-1, 1)):
            candidate = example(k, letter, length, sign, target=target)
            for key in ("sites", "constraints", "readouts", "parameters"):
                if scene[key] != candidate[key]:
                    raise AssertionError(("candidate changed geometric design", key))
            pose = decode(scene, candidate["lift"])
            polynomial = (length ** (2**k) - target) ** 2 + 1 + sign
            check_scalars(scene, pose, length, polynomial)
            symbol = check_edges(scene, pose, length)
            if symbol != ("E" if sign < 0 else "Z"):
                raise AssertionError(("wrong observed orientation", sign, symbol))
            failed = [row for row in scene["constraints"] if not holds(pose, row)]
            expected = Counter()
            if letter and symbol != letter:
                expected["alkene"] += 1
            if sign < 0 and length ** (2**k) == target:
                expected["dot"] += 1
            if Counter(row[0] for row in failed) != expected:
                raise AssertionError(
                    (k, target, length, sign, letter, failed, expected)
                )
            count += 1
    return count


def main() -> None:
    linked_parameters()
    perturb_tip()
    eps = F(1, 10**60)
    count = replay(1, 2, [F(1), F(7, 5), F(3, 2)])
    count += replay(3, 2, [F(109, 100), F(11, 10)])
    count += replay(8, 2, [F(3, 2)])
    count += replay(1, 4, [2 - eps, F(2), 2 + eps])
    print(f"Exact ring length replay passed for {count} candidates.")


if __name__ == "__main__":
    main()
