"""Certify the cube estimates in guard-bridge.md §4 by rational enclosures.

Assume the stated exact construction (including bond identities, the hand
signs, and the strict XBY exception). This replay checks the numerical
estimates and the additional uniform screening conditions. It also covers
the exceptional configuration when the guard is replaced by XY ≥ 1.

Set t=1/n, v=n(r+t-1). The rectangle 0≤t≤1/N, |v|≤1/5 includes every
specified length for n≥N and the limiting cube. A separate rectangle lets
t and r vary independently. A certificate for one box applies to every
point in that box, including the edges.
"""

from __future__ import annotations

from fractions import Fraction as F
from itertools import combinations, product

from check_ring_square_bridge import Box, bounds, enclosure

Point = tuple[Box, Box, Box]
Pose = dict[str, Point]
ZERO = bounds(0)
HALF = F(1, 2)
R = enclosure(HALF)
EDGES = ("BX", "CX", "UX", "BY", "CY", "VY", "UA", "VA", "BA", "CD", "UD", "VD")
# Isometric reference cube under (i,j,k) ↦ (R(i-k), j, R(1-i-k)).
BITS = dict(
    zip(
        "BXCYUAVD",
        ("000", "100", "101", "001", "110", "010", "011", "111"),
        strict=True,
    )
)
LIMIT = {
    name: (R * (int(i) - int(k)), bounds(int(j)), R * (1 - int(i) - int(k)))
    for name, (i, j, k) in BITS.items()
}
NEIGHBORS = {i: {j for e in EDGES if i in e for j in e if i != j} for i in BITS}
BENDS = [
    (a, i, b)
    for i, others in NEIGHBORS.items()
    for a, b in combinations(sorted(others), 2)
]
NONBONDS = [(a, b) for a, b in combinations(BITS, 2) if b not in NEIGHBORS[a]]


def magnitude(x: Box) -> F:
    return max(abs(x.lo), abs(x.hi))


def reciprocal(x: Box) -> Box:
    if x.lo <= 0:
        raise AssertionError(("positive denominator required", x))
    return Box(1 / x.hi, 1 / x.lo)


def below(x: Box, limit: str, name: str) -> None:
    if magnitude(x) >= F(limit):
        raise AssertionError((name, x, limit))


def cap(y: Box, length: Box, w: Box, estimate: bool) -> tuple[Box, Box]:
    """Bound H and K for either of the two three-sphere intersections."""
    p = y * y + HALF
    t2 = p * length - w * w
    radical = enclosure(t2)
    h = (w * y + R * radical) * reciprocal(p)
    k = (y * radical - R * w) * reciprocal(p)
    if estimate:
        below(p - F(3, 2), "0.0003", "P")
        below(length - HALF, "0.0015", "L")
        if magnitude(w + HALF) > F(1, 2000):
            raise AssertionError(("W", w))
        below(t2 - HALF, "0.003", "T²")
        below(radical - R, "0.0022", "T")
        below(h, "0.0016", "H")
        below(k - R, "0.002", "K")
    return h, k


def layout(t: Box, v: Box, *, estimate: bool = False) -> tuple[Pose, Box]:
    """Use the exact dependence of d² on e=t*v to keep the enclosures tight."""
    r = 1 - t * (1 - v)
    e = t * v
    e2 = Box(max(F(0), (e * e).lo), (e * e).hi)
    d2 = 2 + 2 * e + e2 - t * t
    return construct(t, r, d2, estimate=estimate), r


def construct(t: Box, r: Box, d2: Box, *, estimate: bool = False) -> Pose:
    """Enclose the drawing given a valid bound d2 on 1+r²+2tr."""
    d = enclosure(d2)
    s = F(1, 3) * (d - enclosure(3 - HALF * d2))
    if (d - 2 * s).lo <= 0 or r.lo <= 0:
        raise AssertionError("positive cosine branch and length required")
    c = enclosure(1 - s * s)
    m = HALF * d
    y = c - R * s
    q = (1 + r * t) * reciprocal(d)
    if estimate:
        if magnitude(d2 - 2) > F("0.000401"):
            raise AssertionError(("d²", d2))
        below(d - 2 * R, "0.00015", "d")
        below(s, "0.00008", "s")
        below(1 - c, "0.00000001", "c")
        below(m - R, "0.0001", "m")
        below(q - R, "0.001", "q")
        below(y - 1, "0.0001", "y")
    ha, ka = cap(y, 1 - q * q, HALF * (r * t - 1), estimate)
    hd, kd = cap(y, 1 - m * m, m * m - 1, estimate)
    return {
        "B": (ZERO, ZERO, R),
        "C": (ZERO, ZERO, -R),
        "X": (R * c, -R * s, ZERO),
        "Y": (-R * c, -R * s, ZERO),
        "U": (m, y, ZERO),
        "V": (-m, y, ZERO),
        "A": (m - q, y + ha, ka),
        "D": (ZERO, y + hd, -kd),
    }


def check_graph() -> None:
    """Every disjoint reference pair is separated by a full unit in one axis."""
    if set(BITS.values()) != {"".join(b) for b in product("01", repeat=3)}:
        raise AssertionError("incomplete reference cube")
    if len(BENDS) != 24 or len(NONBONDS) != 16:
        raise AssertionError("wrong incidence counts")
    for i, j in EDGES:
        if sum(a != b for a, b in zip(BITS[i], BITS[j])) != 1:
            raise AssertionError(("not a cube edge", i, j))
    pairs = [(e, f) for e, f in combinations(EDGES, 2) if set(e).isdisjoint(f)]
    if len(pairs) != 42:
        raise AssertionError("wrong segment count")
    for e, f in pairs:
        if not any(
            {BITS[i][k] for i in e}.isdisjoint(BITS[i][k] for i in f) for k in range(3)
        ):
            raise AssertionError(("no separating axis", e, f))


def movement_squared(p: Pose) -> F:
    """A bound for every site and hence, by convexity, every point on each bond."""
    return max(sum(magnitude(a - b) ** 2 for a, b in zip(p[i], LIMIT[i])) for i in BITS)


def distance_squared(a: Point, b: Point) -> Box:
    return sum(((x - y) * (x - y) for x, y in zip(a, b)), ZERO)


def bend_dot(a: Point, center: Point, b: Point) -> Box:
    return sum(((x - z) * (y - z) for x, z, y in zip(a, center, b)), ZERO)


def bare_bounds() -> None:
    """The unscreened cube already works for every integer n≥3.

    Enclose the whole rectangle by 8×8 closed boxes. Distinct vertices
    and nonincident edges start at least one unit apart. The strict
    lower test at B still uses the algebraic identity cos XBY = s².
    """
    for i, j in product(range(8), repeat=2):
        t = Box(F(i, 24), F(i + 1, 24))
        v = Box(F(j - 4, 20), F(j - 3, 20))
        p, _ = layout(t, v)
        if movement_squared(p) >= HALF**2:
            raise AssertionError(("excess displacement for bare cube", t, v))
        if bend_dot(p["X"], p["B"], p["Y"]).hi >= F(1, 50):
            raise AssertionError(("upper guard", t, v))
        if distance_squared(p["X"], p["Y"]).lo <= 1:
            raise AssertionError(("pucker clearance", t, v))
    # sqrt(n²+1)−n decreases with n and is <1/5 already at n=3.
    if 3**2 + 1 >= (3 + F(1, 5)) ** 2:
        raise AssertionError("exception outside the prescribed interval")
    # At n=2 the lower endpoint r=2/5 cannot form triangle BAV.
    if (1 + F(2, 5)) ** 2 >= 2:
        raise AssertionError("missing n=2 triangle obstruction")


def published_bounds() -> None:
    """Replay the original n≥1000 argument through the final angular margin."""
    p, _ = layout(Box(F(0), F(1, 1000)), Box(-F(1, 5), F(1, 5)), estimate=True)
    move = F("0.004")
    if movement_squared(p) >= move**2:
        raise AssertionError("excess displacement")
    error = 2 * move
    if 2 <= (F(7, 5) + error) ** 2 or error >= 1:
        raise AssertionError("insufficient separation")
    if (2 * error + error**2) * 60 >= (1 - error) ** 2:
        raise AssertionError("insufficient angular margin")


def screened_pose(p: Pose, r: Box) -> bool:
    """Check all angles and nonbond distances directly, including both end caps."""
    # Reference edges start at least one unit apart if nonincident.
    if movement_squared(p) >= F(1, 16) ** 2:
        return False
    for i, j in NONBONDS:
        d2 = distance_squared(p[i], p[j])
        if d2.lo <= F(7, 5) ** 2:
            return False
    for a, i, b in BENDS:
        dot = bend_dot(p[a], p[i], p[b])
        # All arms have exact unit length except VA. This comparison
        # uses a positive lower bound for the product of both arm lengths.
        scale = r.lo if i + a in ("VA", "AV") or i + b in ("VA", "AV") else F(1)
        if 60 * magnitude(dot) >= scale:
            return False
    return True


def fixed_rectangle() -> None:
    """One common VA interval works for every UAV cosine in [−1/1000,0].

    The increasing function r²+2tr−1 is negative at the lower endpoint
    for every allowed t and nonnegative at the upper endpoint. The unique
    zero is the exception for the strict guard, including r=1 when t=0.
    """
    t = Box(F(0), F(1, 1000))
    r = Box(F(999, 1000), F(1))
    p = construct(t, r, 1 + r * r + 2 * t * r)
    if not screened_pose(p, r):
        raise AssertionError("screen failed on independent t,r rectangle")
    if r.lo**2 + 2 * t.hi * r.lo >= 1 or r.hi**2 + 2 * t.lo * r.hi < 1:
        raise AssertionError("missing exception on common VA interval")


def halves(x: Box) -> tuple[Box, Box]:
    mid = (x.lo + x.hi) / 2
    return Box(x.lo, mid), Box(mid, x.hi)


def certify(t: Box, v: Box, depth: int = 0) -> int:
    """Split only unresolved rectangles. Exhausting the depth budget fails."""
    if screened_pose(*layout(t, v)):
        return 1
    if depth >= 10:
        raise AssertionError(("unresolved box", t, v))
    return sum(certify(a, b, depth + 1) for a, b in product(halves(t), halves(v)))


def main() -> None:
    check_graph()
    bare_bounds()
    published_bounds()
    fixed_rectangle()
    count = certify(Box(F(0), F(1, 73)), Box(-F(1, 5), F(1, 5)))
    # BY and YV are perpendicular unit bonds, so BV²=2. At the lower
    # endpoint for n=72, BA=1 forces |cos BAV|=(1/r-r)/2. This increases
    # as r decreases, excluding all smaller n with positive lower endpoint.
    r = 1 - F(6, 5 * 72)
    if (1 / r - r) / 2 - F(1, 60) != F(1, 7080):
        raise AssertionError("wrong n=72 obstruction")
    print(
        "Cube estimates passed for n≥1000 and the bare cube for n≥3. "
        f"All 24 angle, 16 nonbond and 42 segment checks passed for n≥73 on {count} closed boxes. "
        "The n=2 and n=72 lower endpoints fail their respective tests. "
        "Independent t∈[0,0.001] and VA∈[0.999,1] also pass the screen."
    )


if __name__ == "__main__":
    main()
