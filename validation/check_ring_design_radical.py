"""Replay every row of the k=1 design at √2 and at √2 ± 10⁻⁶⁰.

Interpolate the unnormalized directions from five ordinary lifts. This
proposes a candidate only. The actual symbolic rows, injectivity and bond
intersections are checked independently in the ordered field Q(√2).
Each point remains a direction times the positive root of a squared scale.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import ZERO, dot, holds
from check_ring_design_length import check_edges, check_scalars
from ring_design_length import example


@total_ordering
@dataclass(frozen=True, eq=False)
class Q:
    """Represent a + b√2. Compare opposite signs by rational squares."""

    a: F
    b: F = F(0)

    def __add__(self, value: Scalar) -> Q:
        v = field(value)
        return Q(self.a + v.a, self.b + v.b)

    __radd__ = __add__

    def __neg__(self) -> Q:
        return Q(-self.a, -self.b)

    def __sub__(self, value: Scalar) -> Q:
        return self + (-value)

    def __rsub__(self, value: Scalar) -> Q:
        return -self + value

    def __mul__(self, value: Scalar) -> Q:
        v = field(value)
        return Q(self.a * v.a + 2 * self.b * v.b, self.a * v.b + self.b * v.a)

    __rmul__ = __mul__

    def __truediv__(self, value: Scalar) -> Q:
        v = field(value)
        norm = v.a**2 - 2 * v.b**2
        return self * Q(F(v.a, norm), F(-v.b, norm))

    def __pow__(self, power: int) -> Q:
        if power != 2:
            return NotImplemented
        return self * self

    def __eq__(self, value: object) -> bool:
        if isinstance(value, Q):
            return self.a == value.a and self.b == value.b
        return self.b == 0 and self.a == value

    def __hash__(self) -> int:
        return hash((self.a, self.b)) if self.b else hash(self.a)

    def __lt__(self, value: Scalar) -> bool:
        d = self - value
        if d.b > 0:
            return d.a < 0 and d.a**2 > 2 * d.b**2
        if d.b < 0:
            return d.a < 0 or d.a**2 < 2 * d.b**2
        return d.a < 0

    def __abs__(self) -> Q:
        return -self if self < 0 else self

    def __bool__(self) -> bool:
        return bool(self.a or self.b)


Scalar = int | F | Q
Point = tuple[tuple[Q, Q, Q], Q]
ROOT = Q(F(0), F(1))
EPS = F(1, 10**60)


def field(value: Scalar) -> Q:
    return value if isinstance(value, Q) else Q(F(value))


def candidate(scene: dict, samples: dict[int, dict], length: Q) -> dict[str, Point]:
    """Evaluate Lagrange weights, then recompute the exact squared scales."""
    weights = {
        i: prod((length - j) / (i - j) for j in samples if i != j) for i in samples
    }
    radii = {
        row[2]: F(row[3]["lower"])
        for row in scene["constraints"]
        if row[:2] == ["nonbond", "O"]
    }
    pose: dict[str, Point] = {}
    by_norm: dict[Q, list[Point]] = {}
    for site in scene["sites"]:
        coords = []
        for axis in range(3):
            coords.append(
                sum(
                    weights[i] * F(sample[site]["direction"][axis])
                    for i, sample in samples.items()
                )
            )
        a = coords[0], coords[1], coords[2]
        s = field(radii[site] ** 2) / dot(a, a) if site in radii else field(1)
        if s <= 0:
            raise AssertionError("invalid squared scale")
        norm = dot(a, a) * s
        for b, t in by_norm.setdefault(norm, []):
            d = dot(a, b)
            if d >= 0 and d**2 * s * t == norm**2:
                raise AssertionError("coincident sites")
        by_norm[norm].append((a, s))
        pose[site] = a, s
    if len(pose) != len(scene["sites"]) or pose["O"][0] != ZERO:
        raise AssertionError("wrong lift domain or origin")
    return pose


def replay(sign: int) -> None:
    """Check both the free design and each specified-letter instance."""
    scene = example(1, None)
    samples = {i: example(1, None, F(i), sign)["lift"] for i in range(1, 6)}
    for length in (ROOT - EPS, ROOT, ROOT + EPS):
        pose = candidate(scene, samples, length)
        polynomial = (length**2 - 2) ** 2 + 1 + sign
        check_scalars(scene, pose, length, polynomial)
        symbol = check_edges(scene, pose, length)
        if symbol != ("Z" if sign == 1 else "E"):
            raise AssertionError("unexpected alkene geometry")
        for letter in (None, "E", "Z"):
            request = example(1, letter)
            for key in ("sites", "parameters", "readouts"):
                if request[key] != scene[key]:
                    raise AssertionError(
                        ("changing the letter changed the design", key)
                    )
            failed = [row for row in request["constraints"] if not holds(pose, row)]
            expected = []
            if sign == -1 and length == ROOT:
                (zero_output,) = (
                    row
                    for row in scene["constraints"]
                    if row[0] == "dot"
                    and row[1].startswith("X")
                    and row[2:] == ["O", "A", {"lower": "0", "openLeft": True}]
                    and pose[row[1]][0][0] == 0
                )
                expected.append(zero_output)
            if letter is not None and letter != symbol:
                ring = scene["readouts"][0]["ring"]
                expected.append(["alkene", *ring[:4], letter])
            if failed != expected:
                raise AssertionError((length, sign, letter, failed, expected))


def main() -> None:
    if not (F(7, 5) < ROOT < F(3, 2) and ROOT**2 == 2):
        raise AssertionError("wrong ordered root")
    if not (0 < (ROOT - EPS) ** 2 < 2 < (ROOT + EPS) ** 2):
        raise AssertionError("lost the two-sided perturbation")
    for sign in (-1, 1):
        replay(sign)
    print(
        "Exact Q(√2) replay passed. E fails only at √2 among the three sampled lengths."
    )


if __name__ == "__main__":
    main()
