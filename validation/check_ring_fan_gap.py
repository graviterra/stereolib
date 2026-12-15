"""Reconstruct five sites and check rows, all clearances and segment pairs.

Use an affine frame with metric diag(1,1/3,h/3), h>0. Segment incidence
and determinant signs are unchanged. Only a single radical is required
for both tips. No floating-point tolerances enter any comparison.
"""

from __future__ import annotations

import sys
from dataclasses import dataclass
from fractions import Fraction as F
from functools import total_ordering
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import ZERO, cross, dot, meet, sub
from ring_fan_gap import feasible, scene


@total_ordering
@dataclass(frozen=True, eq=False)
class Root:
    """a+b√d in the one real embedding, even when d is a square."""

    a: F
    b: F
    d: F

    def parts(self, other: Root | F) -> tuple[F, F]:
        if not isinstance(other, Root):
            return F(other), F(0)
        if other.d != self.d:
            raise AssertionError("mixed radicals")
        return other.a, other.b

    def __add__(self, other: Root | F) -> Root:
        x, y = self.parts(other)
        return Root(self.a + x, self.b + y, self.d)

    __radd__ = __add__

    def __neg__(self) -> Root:
        return Root(-self.a, -self.b, self.d)

    def __sub__(self, other: Root | F) -> Root:
        return self + (-other)

    def __rsub__(self, other: Root | F) -> Root:
        return -self + other

    def __mul__(self, other: Root | F) -> Root:
        x, y = self.parts(other)
        return Root(self.a * x + self.b * y * self.d, self.a * y + self.b * x, self.d)

    __rmul__ = __mul__

    def sign(self) -> int:
        x, y = self.a, self.b
        if x * y < 0:
            x *= x * x - y * y * self.d
        elif not x and self.d:
            x = y
        return (x > 0) - (x < 0)

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, (Root, F, int)):
            return NotImplemented
        return (self - other).sign() == 0

    def __lt__(self, other: Root | F) -> bool:
        return (self - other).sign() < 0


def frame(a: F, s: F) -> tuple[dict, F]:
    """The two tips use opposite signs of the height above plane BCA."""
    u, v = a * (3 - a), s * (3 - s)
    h = u or v or F(1)
    return {
        "B": (-F(1, 2), 0, 0),
        "C": (F(1, 2), 0, 0),
        "A": (0, F(3, 2), 0),
        "X": (0, F(3, 2) - a, int(bool(u))),
        "Y": (0, F(3, 2) - s, Root(F(0), F(-1), v / h)),
    }, h


def inner(x: tuple, y: tuple, h: F) -> F | Root:
    return x[0] * y[0] + F(1, 3) * (x[1] * y[1] + h * x[2] * y[2])


def holds(p: dict, h: F, row: list) -> bool:
    match row:
        case ["bond" | "nonbond", i, j, band]:
            d = sub(p[i], p[j])
            if band == {"lower": "0", "openLeft": True}:
                return inner(d, d, h) > 0
            if band != {"lower": "1", "upper": "1"}:
                raise AssertionError(row)
            return inner(d, d, h) == 1
        case ["hand", i, j, k, l, sense]:
            u, v, w = (sub(p[t], p[i]) for t in (j, k, l))
            volume = dot(cross(u, v), w)
            return {"positive": volume > 0, "negative": volume < 0}[sense]
        case ["bend", i, j, k, band]:
            u, v = sub(p[i], p[j]), sub(p[k], p[j])
            if inner(u, u, h) != 1 or inner(v, v, h) != 1:
                raise AssertionError("the bend must have unit arms")
            if band == {"lower": "-1/2", "openLeft": True}:
                return inner(u, v, h) > F(-1, 2)
            if band != {"lower": "1/2", "upper": "1/2"}:
                raise AssertionError(row)
            return inner(u, v, h) == F(1, 2)
        case _:
            raise AssertionError(row)


def closed_meet(a: tuple, b: tuple, c: tuple, d: tuple) -> bool:
    """Extend the nonzero segment test to the collapsed AY negative control."""
    if a == b or c == d:
        if c == d:
            a, b, c, d = c, d, a, b
        u, v = sub(a, c), sub(a, d)
        return cross(u, v) == ZERO and dot(u, v) <= 0
    return meet(a, b, c, d)


def intersections(p: dict, edges: list, cage: bool) -> list:
    """Incident edges overlap beyond their common vertex only along the same ray."""
    bad = []
    incident = 0
    for e, f in combinations(edges, 2):
        shared = set(e) & set(f)
        if shared:
            incident += 1
            i = shared.pop()
            u, v = (sub(p[j], p[i]) for j in e + f if j != i)
            hit = cross(u, v) == ZERO and dot(u, v) > 0
        else:
            hit = closed_meet(*(p[i] for i in e + f))
        if hit:
            bad.append((e, f))
    if (len(edges), incident) != ((6, 9) if cage else (9, 24)):
        raise AssertionError("unexpected bond graph")
    return bad


def inventory(data: dict, both: bool, cage: bool) -> None:
    """Pin every row independently of whether a candidate satisfies it."""
    params = [["A", "X"], ["A", "Y"]] if both else [["A", "Y"]]
    if (
        data["sites"] != list("BCAXY")
        or data["parameters"] != params
        or data["readouts"]
    ):
        raise AssertionError("unexpected sites, parameters or readouts")
    unit = {"lower": "1", "upper": "1"}
    expected = [
        ["hand", "X", "C", "B", "A", "positive"],
        ["hand", "Y", "C", "B", "A", "negative"],
        ["bend", "X", "B", "Y", {"lower": "-1/2", "openLeft": True}],
    ]
    for i, j in product("BCA", "XY"):
        bound = {"lower": "0", "openLeft": True} if [i, j] in params else unit
        expected.append(["bond", i, j, bound])
    for i, j in combinations("BCA", 2):
        if cage and not both:
            expected.append(["bend", i, "X", j, {"lower": "1/2", "upper": "1/2"}])
        else:
            expected.append(["nonbond" if cage else "bond", i, j, unit])
    rows = data["constraints"]
    if len(rows) != len(expected) or any(row not in rows for row in expected):
        raise AssertionError("missing, duplicated or altered fan row")


def check_mutations() -> None:
    """Duplicate a constraint of the same type, preserving the row count."""
    for both, cage in product((False, True), repeat=2):
        for first, second in ((0, 1), (3, 4), (9, 10)):
            data = scene(both=both, cage=cage)
            rows = data["constraints"]
            rows[first] = rows[second]
            try:
                inventory(data, both, cage)
            except AssertionError:
                continue
            raise AssertionError(("accepted a duplicate", both, cage, first, second))


def replay(a: F, s: F, both: bool, cage: bool) -> None:
    data = scene(both=both, cage=cage)
    inventory(data, both, cage)
    p, h = frame(a, s)
    distances = {}
    for i, j in combinations(data["sites"], 2):
        d = sub(p[i], p[j])
        distances[i + j] = inner(d, d, h)
    if [distances[i + j] for i, j in data["parameters"]] != ([a, s] if both else [s]):
        raise AssertionError("wrong ordinary lengths")
    if (
        (a == 1 and F(25, 16) <= s <= F(9, 4))
        or (F(36, 25) <= min(a, s) <= max(a, s) <= F(25, 16))
    ) and min(distances.values()) < 1:
        raise AssertionError("lost unit site separation")
    rows = data["constraints"]
    failed = [r for r in rows if not holds(p, h, r)]
    distinct = min(distances.values()) > 0
    if (distinct and not failed) != feasible(s, a):
        raise AssertionError((a, s, failed))
    if (
        0 < a < 3
        and 0 < s < 3
        and a + s == 3
        and (
            [r[:4] for r in failed] != [["bend", "X", "B", "Y"]] or distances["XY"] != 3
        )
    ):
        raise AssertionError("the gap must be a single strict bend equality")
    edges = [r[1:3] for r in rows if r[0] == "bond"]
    hits = intersections(p, edges, cage)
    if s == 0:
        if distinct or len(hits) != (2 if cage else 6):
            raise AssertionError("AY collapse did not produce the expected overlaps")
    elif hits != (
        []
        if cage
        else [(["B", "C"], ["A", i]) for i, t in (("X", a), ("Y", s)) if t == 3]
    ):
        raise AssertionError((a, s, hits))


def main() -> None:
    check_mutations()
    eps = F(1, 10**60)
    fixed = [F(0), eps, F(1), F(25, 16), 2 - eps, F(2), 2 + eps, F(9, 4), 3 - eps, F(3)]
    grid = [F(96 + i, 80) ** 2 for i in range(5)]
    pairs = list(product(grid, repeat=2))
    if any(a + s == 3 for a, s in pairs):
        raise AssertionError("unexpected rational point on AX²+AY²=3")
    for a in (F(36, 25), F(3, 2), F(39, 25)):
        pairs.extend((a, 3 - a + t) for t in (-eps, F(0), eps))
    for cage in (False, True):
        for s in fixed:
            replay(F(1), s, False, cage)
        for a, s in pairs:
            replay(a, s, True, cage)
    if any(feasible(t) or feasible(F(1), t) for t in (-eps, 3 + eps)):
        raise AssertionError("out-of-domain square")
    print(
        f"Exact fan replay passed for {2 * (len(fixed) + len(pairs))} candidates. Only the strict bend fails at the interior gap."
    )


if __name__ == "__main__":
    main()
