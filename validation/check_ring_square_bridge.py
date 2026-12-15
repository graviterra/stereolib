"""Exact identities and outward rational enclosures on the entire VA interval.

Scale all coordinates by L=2d. Every coordinate is then a polynomial
in r and four radicals whose squares are quadratic polynomials in r.
Equality uses formal reduction. Strict inequalities use enclosing boxes.
"""

from __future__ import annotations

import sys
from collections import Counter
from collections.abc import Callable
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from typing import TypeVar

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import cross, dot, sub
from ring_square_bridge import feasible, scene

LO, HI = F(47, 50), F(24, 25)
# Coefficients in ascending powers of r for d², k², R² and (L A_z)².
SQUARES = {
    1: (1, F(1, 10), 1),
    2: (F(5, 2), F(-1, 20), F(-1, 2)),
    4: (F(1, 2),),
    8: (F(-16, 25), F(-8, 125), F(67, 20)),
}


@dataclass
class Form:
    """Keys are the power of r and the bitset of radicals with odd powers."""

    terms: dict[tuple[int, int], F]

    def __add__(self, other: Form | F) -> Form:
        out = self.terms.copy()
        for key, v in terms(other).items():
            out[key] = out.get(key, 0) + v
        return Form(out)

    __radd__ = __add__

    def __neg__(self) -> Form:
        return Form({k: -v for k, v in self.terms.items()})

    def __sub__(self, other: Form | F) -> Form:
        return self + (-other)

    def __rsub__(self, other: Form | F) -> Form:
        return -self + other

    def __mul__(self, other: Form | F) -> Form:
        out = Counter()
        for (i, m), x in self.terms.items():
            for (j, n), y in terms(other).items():
                poly = {i + j: x * y}
                for bit, coeffs in SQUARES.items():
                    if m & n & bit:
                        reduced = Counter()
                        for degree, v in poly.items():
                            for t, z in enumerate(coeffs):
                                reduced[degree + t] += z * v
                        poly = reduced
                for degree, v in poly.items():
                    out[degree, m ^ n] += v
        return Form({k: v for k, v in out.items() if v})

    __rmul__ = __mul__


def terms(x: Form | F) -> dict:
    return x.terms if isinstance(x, Form) else {(0, 0): F(x)}


def equal(a: Form | F, b: Form | F) -> None:
    if any(terms(a - b).values()):
        raise AssertionError(("nonzero polynomial", a - b))


def obstruction() -> None:
    """At d²=2 exclude both opposite-tangent placements, including the second branch."""
    # In the circle plane take e=(1,0), f=(m,n) unit. The ordered
    # hands force U=(R,1), V=(Rm+n,Rn-m). Check the linear dot formula
    # on a basis. Since |U|²=|V|²=3/2, d²=3+m−4Rn.
    R = Form({(0, 4): F(1)})
    equal(R * R, F(1, 2))
    for x, y in ((F(1), F(0)), (F(0), F(1))):
        equal(R * (R * x + y) + (R * y - x), -x / 2 + 2 * R * y)
    # 1+m=4Rn, n²=1-m². Squaring gives a necessary condition.
    m = Form({(1, 0): F(1)})
    equal((1 + m) * (1 + m) - 8 * (1 - m * m), (1 + m) * (9 * m - 7))
    cosines = tuple((1 + t) / 2 for t in (F(-1), F(7, 9)))
    if cosines != (0, F(8, 9)) or any(0 < t < F(1, 50) for t in cosines):
        raise AssertionError("unexpected branch admitted")


@dataclass(frozen=True)
class Box:
    lo: F
    hi: F

    def __add__(self, other: Box | F) -> Box:
        v = bounds(other)
        return Box(self.lo + v.lo, self.hi + v.hi)

    __radd__ = __add__

    def __neg__(self) -> Box:
        return Box(-self.hi, -self.lo)

    def __sub__(self, other: Box | F) -> Box:
        return self + (-other)

    def __rsub__(self, other: Box | F) -> Box:
        return -self + other

    def __mul__(self, other: Box | F) -> Box:
        v = bounds(other)
        vals = self.lo * v.lo, self.lo * v.hi, self.hi * v.lo, self.hi * v.hi
        return Box(min(vals), max(vals))

    __rmul__ = __mul__


def bounds(x: Box | F) -> Box:
    return x if isinstance(x, Box) else Box(F(x), F(x))


def enclosure(x: Box | F) -> Box:
    v = bounds(x)
    if v.lo <= 0:
        raise AssertionError(("radicand", v))
    scale = 10**12
    return Box(
        F(isqrt(v.lo * scale**2 // 1), scale), F(isqrt(v.hi * scale**2 // 1) + 1, scale)
    )


T = TypeVar("T", Form, Box)


def coordinates(
    r: T, root: Callable[[T | F], T]
) -> tuple[dict[str, tuple[T, T, T]], T, T, T, T]:
    d2 = 1 + r * (r + F(1, 10))
    d = root(d2)
    k = root(3 - F(1, 2) * d2)
    radius = root(F(1, 2))
    L = 2 * d
    s = F(1, 3) * (d - k)
    c = radius * (d - 2 * s)
    x, y, z = L * radius * c, -L * radius * s, L * radius
    u, w = d2, y + L * c
    q = 2 + r * F(1, 10)
    height = root(F(84, 25) * d2 - q * q)
    zero = 0 * r
    return (
        {
            "B": (zero, zero, z),
            "C": (zero, zero, -z),
            "X": (x, y, zero),
            "Y": (-x, y, zero),
            "U": (u, w, zero),
            "V": (-u, w, zero),
            "A": (u - q, w + F(2, 5) * L, height),
        },
        L,
        s,
        c,
        k,
    )


def identities(rows: list) -> None:
    r = Form({(1, 0): F(1)})
    masks = iter(SQUARES)

    def root(q: Form | F) -> Form:
        v = Form({(0, next(masks)): F(1)})
        equal(v * v, q)
        return v

    p, L, s, c, k = coordinates(r, root)
    equal(c * c + s * s, 1)
    equal(s * (L + 2 * k), r * r + r * F(1, 10) - 1)
    equal(400 * s * (L + 2 * k), (20 * r + 1) * (20 * r + 1) - 401)
    for row in rows:
        match row:
            case ["bond", i, j, band]:
                delta = sub(p[i], p[j])
                if (i, j) == ("V", "A"):
                    if band != {"lower": str(LO), "upper": str(HI)}:
                        raise AssertionError(row)
                    equal(dot(delta, delta), L * L * r * r)
                else:
                    if band != {"lower": "1", "upper": "1"}:
                        raise AssertionError(row)
                    equal(dot(delta, delta), L * L)
            case ["hand", i, j, a, b, sign]:
                u, v, w = (sub(p[t], p[i]) for t in (j, a, b))
                equal(
                    dot(cross(u, v), w),
                    {"positive": 1, "negative": -1}[sign] * L * L * L,
                )
            case ["bend", i, j, a, band]:
                val = dot(sub(p[i], p[j]), sub(p[a], p[j]))
                if j in ("B", "C"):
                    equal(val, L * L * s * s)
                elif j in ("X", "Y", "A"):
                    target = "-1/20" if j == "A" else "0"
                    if band != {"lower": target, "upper": target}:
                        raise AssertionError(("incorrect fixed bend", row))
                    equal(val, F(target) * L * L * (r if j == "A" else 1))


def positive(value: Box, label: object) -> None:
    if value.lo <= 0:
        raise AssertionError((label, value))


def separated(p: dict, L: Box, i: str, j: str, a: str, b: str) -> bool:
    """Certify distance ≥ r for both entire segments, sharply for YV vs UA."""
    if i + j + a + b in ("XUVA", "YVUA"):
        # The difference is v + t*u − w*z, with t,w ∈ [0,1].
        # Positive linear terms and a nonnegative squared norm imply
        # the exact minimum |v| at t=w=0. This is UA=1 or VA=r.
        v, u, z = sub(p[j], p[b]), sub(p[i], p[j]), sub(p[a], p[b])
        return dot(v, u).lo > 0 and dot(v, z).hi < 0
    for normal in product((-1, 0, 1), repeat=3):
        norm = dot(normal, normal)
        if norm:
            gap = min(dot(normal, p[t]).lo for t in (i, j)) - max(
                dot(normal, p[t]).hi for t in (a, b)
            )
            if gap > 0 and gap * gap > norm * L.hi * L.hi * HI**2:
                return True
    return False


def screen(rows: list, r: Box) -> None:
    p, L, s, c, _ = coordinates(r, enclosure)
    positive(c, "cosine branch")
    if max(abs(s.lo), abs(s.hi)) >= F(1, 200):
        raise AssertionError(("s", s))
    # Since c²=1−s² and c>0, this also implies c>0.999975.
    positive(L - F(14, 5), "d lower")
    positive(F(20, 7) - L, "d upper")
    q = 2 + r * F(1, 10)
    positive(q - F(7, 10) * L, "q lower")
    positive(F(3, 4) * L - q, "q upper")
    positive(p["A"][1] - F(1396, 1000) * L, "A y bound")
    positive(F(592, 1000) * L - p["A"][2], "A z bound")
    for row in rows:
        match row:
            case ["bend", i, j, k, band] if j in "BC":
                if band != {
                    "lower": "0",
                    "upper": "1/50",
                    "openRight": True,
                    **({"openLeft": True} if j == "B" else {}),
                }:
                    raise AssertionError(row)
                # cos = s². The sign at the missing point is handled algebraically.
                positive(F(1, 50) - s * s, row)
            case ["bend", i, j, k, band] if j in "UV":
                if band != {
                    "lower": "-1/2",
                    "upper": "-1/3",
                    "openLeft": True,
                    "openRight": True,
                }:
                    raise AssertionError(row)
                value = dot(sub(p[i], p[j]), sub(p[k], p[j]))
                scale = L * L * (r if j == "V" else 1)
                positive(value - F(band["lower"]) * scale, row)
                positive(F(band["upper"]) * scale - value, row)
            case ["nonbond", i, j, band]:
                if band != {"lower": "7/5", "openLeft": True}:
                    raise AssertionError(row)
                v = sub(p[i], p[j])
                positive(dot(v, v) - F(band["lower"]) ** 2 * L * L, row)
            case ["disjoint", i, j, a, b]:
                if not separated(p, L, i, j, a, b):
                    raise AssertionError(row)
    edges = [row[1:3] for row in rows if row[0] == "bond"]
    for e, f in combinations(edges, 2):
        if common := set(e) & set(f):
            j = common.pop()
            u, v = (sub(p[i], p[j]) for i in e + f if i != j)
            n = cross(u, v)
            positive(dot(n, n), (e, f))


def inventory(base: dict | None = None, data: dict | None = None) -> list:
    base = scene() if base is None else base
    data = scene(screen=True) if data is None else data
    rows = data["constraints"]
    for model in (base, data):
        if (
            model["sites"] != list("BCXYUVA")
            or model["parameters"] != [["V", "A"]]
            or model["readouts"]
        ):
            raise AssertionError("wrong parameter, sites or readouts")
    core = base["constraints"]
    if rows[:18] != core or Counter(row[0] for row in rows) != {
        "bond": 8,
        "hand": 2,
        "bend": 11,
        "nonbond": 13,
        "disjoint": 17,
    }:
        raise AssertionError("wrong rows")
    hands = {tuple(row[1:]) for row in core if row[0] == "hand"}
    if hands != {("X", "B", "C", "U", "negative"), ("Y", "B", "C", "V", "positive")}:
        raise AssertionError("wrong ordered hands")
    guard = {"lower": "0", "upper": "1/50", "openLeft": True, "openRight": True}
    if ["bend", "X", "B", "Y", guard] not in core or Counter(
        row[2] for row in core if row[0] == "bend"
    ) != {"X": 3, "Y": 3, "A": 1, "B": 1}:
        raise AssertionError("wrong core bends")
    widths = {"bond": 4, "nonbond": 4, "hand": 6, "bend": 5, "disjoint": 5}
    if any(len(row) != widths[row[0]] for row in rows):
        raise AssertionError("wrong row arity")
    edges = ["".join(t[1:3]) for t in core if t[0] == "bond"]
    if edges != ["BX", "CX", "BY", "CY", "XU", "YV", "UA", "VA"]:
        raise AssertionError("unexpected graph")
    pairs = [e + f for e, f in combinations(edges, 2) if set(e).isdisjoint(f)]
    if pairs != ["".join(t[1:]) for t in rows if t[0] == "disjoint"]:
        raise AssertionError("unverified segment pair")
    nonbonds = {"".join(t[1:3]) for t in rows if t[0] == "nonbond"}
    if set(edges) | nonbonds != {i + j for i, j in combinations(data["sites"], 2)}:
        raise AssertionError("unverified site pair")
    for i in data["sites"]:
        neighbors = {j for e in edges if i in e for j in e if j != i}
        bends = {frozenset((t[1], t[3])) for t in rows if t[0] == "bend" and t[2] == i}
        if bends != {frozenset(v) for v in combinations(neighbors, 2)}:
            raise AssertionError("missing bend")
        # Every site and nonincident edge extend to disjoint graph edges.
        if any(not neighbors.difference(e) for e in edges if i not in e):
            raise AssertionError("missing site-to-segment certificate")
    return rows


def check_mutations() -> None:
    """Change both exports identically so prefix comparison cannot catch the error."""
    for center, band in (
        ("X", {"lower": "1/2", "upper": "1"}),
        ("X", {"lower": "0", "upper": "0", "openRight": True}),
        ("Y", {"lower": "0", "upper": "0", "openLeft": True}),
        ("A", {"lower": "-1/20", "upper": "-1/20", "openLeft": True}),
        ("B", {"lower": "0", "upper": "1/50", "openRight": True}),
        ("hand", None),
    ):
        base, data = scene(), scene(screen=True)
        for model in (base, data):
            rows = model["constraints"]
            if center == "hand":
                first, second = (row for row in rows if row[0] == "hand")
                second[:] = first
            else:
                row = next(row for row in rows if row[0] == "bend" and row[2] == center)
                row[-1] = band
        try:
            identities(inventory(base, data))
        except AssertionError:
            continue
        raise AssertionError(("accepted a corrupted bridge", center, band))
    # Keep the screened inventory intact while moving VA out of the core.
    base, data = scene(), scene(screen=True)
    rows = data["constraints"]
    va = next(i for i, row in enumerate(rows) if row[:3] == ["bond", "V", "A"])
    extra = next(i for i, row in enumerate(rows) if row[0] == "nonbond")
    rows[va], rows[extra] = rows[extra], rows[va]
    base["constraints"] = rows[:18]
    try:
        inventory(base, data)
    except AssertionError:
        return
    raise AssertionError("accepted an omitted core bond")


def main() -> None:
    rows = inventory()
    obstruction()
    identities(rows)
    check_mutations()
    subdivisions = 16
    step = (HI - LO) / subdivisions
    for i in range(subdivisions):
        screen(rows, Box(LO + i * step, LO + (i + 1) * step))
    if not ((20 * LO + 1) ** 2 < 401 < (20 * HI + 1) ** 2 and isqrt(401) ** 2 != 401):
        raise AssertionError("wrong exceptional root")
    if not all(feasible(r) for r in (LO, F(19, 20), HI)):
        raise AssertionError("rational query")
    print(
        f"Seven-site bridge exact identities and {subdivisions} interval checks passed. "
        "Missing length (√401−1)/20. Minimum nonincident segment distance equals VA."
    )


if __name__ == "__main__":
    main()
