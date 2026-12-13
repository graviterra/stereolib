"""Certify orientation words on a freely torsioning 1,2,3,4-tetramethylcyclohexane.

Run without arguments for a deterministic JSON certificate summary.
Only witnesses() converts verified coordinates to floating point for export.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, sqrt
from typing import NamedTuple

A, B = 154, 109
LOW_SQUARE = F(1189224, 31)
GATE_SQUARE = F(7906898944, 169209)
EXCLUDE = 212
SCALE = 10**10
EDGES = {tuple(sorted((i, (i + 1) % 6))) for i in range(6)} | {
    (i, i + 6) for i in range(4)
}


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def quadratic(d):
    """Elements a + b sqrt(d). The two fields are kept separate."""

    class Q(NamedTuple):
        a: F
        b: F = F(0)

        def __add__(self, other):
            return Q(self.a + other.a, self.b + other.b)

        def __sub__(self, other):
            return Q(self.a - other.a, self.b - other.b)

        def __mul__(self, other):
            if isinstance(other, Q):
                return Q(
                    self.a * other.a + d * self.b * other.b,
                    self.a * other.b + self.b * other.a,
                )
            return Q(self.a * other, self.b * other)

        def __truediv__(self, n):
            return self * F(1, n)

        def positive(self):
            a, b = self
            if not b:
                return a > 0
            if b > 0:
                return a >= 0 or d * b * b > a * a
            return a > 0 and a * a > d * b * b

        def __float__(self):
            return float(self.a) + sqrt(d) * float(self.b)

    return Q


class Interval(NamedTuple):
    """Closed interval [lo,hi]/SCALE. Round every lower bound down and upper up."""

    lo: int
    hi: int

    def __add__(self, other):
        if isinstance(other, int):
            return Interval(self.lo + other * SCALE, self.hi + other * SCALE)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if isinstance(other, int):
            a, b = self.lo * other, self.hi * other
            return Interval(a, b) if other >= 0 else Interval(b, a)
        values = [a * b for a in self for b in other]
        return Interval(min(values) // SCALE, -(-max(values) // SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if isinstance(other, int):
            require(other > 0, "expected positive divisor")
            return Interval(self.lo // other, -(-self.hi // other))
        require(other.lo > 0, "expected strictly positive interval divisor")
        return self * Interval(SCALE**2 // other.hi, -(-(SCALE**2) // other.lo))

    def root(self):
        require(self.lo >= 0, "negative radicand")
        return Interval(isqrt(self.lo * SCALE), 1 + isqrt(self.hi * SCALE))

    def split(self):
        mid = (self.lo + self.hi) // 2
        return Interval(self.lo, mid), Interval(mid, self.hi)


class Vec(NamedTuple):
    """Physical coordinates are diag(sqrt(2), sqrt(6), 1) times this triple."""

    x: object
    y: object
    z: object

    def __add__(u, v):
        return Vec(u.x + v.x, u.y + v.y, u.z + v.z)

    def __sub__(u, v):
        return Vec(u.x - v.x, u.y - v.y, u.z - v.z)

    def __mul__(u, k):
        return Vec(u.x * k, u.y * k, u.z * k)

    def __truediv__(u, k):
        return Vec(u.x / k, u.y / k, u.z / k)

    def dot(u, v):
        return u.x * v.x * 2 + u.y * v.y * 6 + u.z * v.z

    def cross3(u, v):
        """sqrt(3) times the physical cross product."""
        return Vec(
            (u.y * v.z - u.z * v.y) * 3,
            u.z * v.x - u.x * v.z,
            (u.x * v.y - u.y * v.x) * 6,
        )

    def square(u):
        return u.dot(u)

    def xyz(u):
        return (sqrt(2) * float(u.x), sqrt(6) * float(u.y), float(u.z))


def ring(p, v, one):
    """Alternating triangles in units of one C-C bond."""
    zero = one * 0
    directions = [
        Vec(one * x, one * y, zero) / 2 for x, y in ((2, 0), (-1, 1), (-1, -1))
    ]
    z = Vec(zero, zero, one)
    even = [e * 2 / 3 for e in directions]
    odd = [(z * h - e * q) / 3 for e, h, q in zip(directions, v, p, strict=True)]
    return [even[0], odd[2], even[1], odd[0], even[2], odd[1]]


def ray(points, i, sign):
    u = points[i - 1] - points[i]
    w = points[(i + 1) % 6] - points[i]
    return (u.cross3(w) * sign - (u + w)) / 2


def transverse(points, i, m, t):
    """Three transverse displacements, tan(theta/2) = sqrt(3) t."""
    x = points[i] - points[i - 1] - m / 3
    y = m.cross3(x)
    c, s, den = 1 - 3 * t * t, 2 * t, 1 + 3 * t * t
    for _ in range(3):
        yield (x * c + y * s) / den
        c, s = (-c - 3 * s) / 2, (c - s) / 2


# Each digit n in a phase string denotes t=1/n, with 0 denoting t=0.
LOW = [
    ("0000", 0, "0009"),
    ("0010", 0, "0000"),
    ("0100", 0, "9009"),
    ("0110", 0, "9000"),
    ("0001", 1, "0090"),
    ("1100", 1, "0000"),
    ("0101", 1, "0009"),
    ("1000", 2, "0000"),
]
GATE = [("0100", 0, "0955"), ("1001", 1, "0555")]


def placement(points, word, phases):
    carbons = [r * A for r in points]
    hydrogens = []
    parents = []
    for i, c in enumerate(carbons[:6]):
        sign = -1 if i < 4 and word[i] == "1" else 1
        hydrogens.append(c + ray(points, i, -sign) * B)
        parents.append(i)
        m = ray(points, i, sign)
        if i < 4:
            carbons.append(c + m * A)
        else:
            hydrogens.append(c + m * B)
            parents.append(i)
    for i, n in enumerate(map(int, phases)):
        m = (carbons[i + 6] - carbons[i]) / A
        for x in transverse(points, i, m, F(1, n) if n else F(0)):
            hydrogens.append(carbons[i + 6] + (x + m / 3) * B)
            parents.append(i + 6)
    return carbons, hydrogens, parents


def transform(coords, reverse, reflect):
    """Site map i -> 3-i reverses the previous/next chart at all four sites."""
    carbons, hydrogens, parents = coords
    order = [3, 2, 1, 0, 5, 4, 9, 8, 7, 6] if reverse else list(range(10))

    def image(v):
        return Vec(v.x, v.y, v.z * (-1)) if reflect else v

    return (
        [image(carbons[i]) for i in order],
        [image(v) for v in hydrogens],
        [order[i] for i in parents],
    )


def verify(word, coords, bound):
    """Reconstruct normalized rays from the final, possibly relabelled, coordinates."""
    c, h, parents = coords
    Q = type(c[0].x)
    require(len(c) == 10 and len(h) == len(parents) == 20, "wrong atom counts")
    groups = [[] for _ in c]
    for i, j in EDGES:
        groups[i].append((c[j] - c[i]) / A)
        groups[j].append((c[i] - c[j]) / A)
    for point, i in zip(h, parents, strict=True):
        groups[i].append((point - c[i]) / B)
    for group in groups:
        require(
            len(group) == 4 and all(v.square() == Q(1) for v in group), "bond length"
        )
        require(
            all(u.dot(v) == Q(F(-1, 3)) for u, v in combinations(group, 2)),
            "bond angle",
        )
    for i, bit in enumerate(word):
        last = h[parents.index(i)]
        u, w, m = (c[j] - last for j in ((i - 1) % 6, (i + 1) % 6, i + 6))
        require(
            (u.cross3(w).dot(m) * (-1) ** int(bit)).positive(), "incorrect chart sign"
        )
    cc = [
        (c[i] - c[j]).square()
        for i, j in combinations(range(10), 2)
        if (i, j) not in EDGES
    ]
    hh = [
        (h[i] - h[j]).square()
        for i, j in combinations(range(20), 2)
        if parents[i] != parents[j]
    ]
    ch = [
        (v - w).square()
        for i, v in enumerate(c)
        for j, w in enumerate(h)
        if parents[j] != i
    ]
    require(len(cc) == 35 and len(hh) == 176 and len(ch) == 180, "pair counts")
    require(all((r - Q(216**2)).positive() for r in ch), "short C-H contact")
    for distances, threshold in [(cc, F(8 * A * A, 3)), (hh, bound)]:
        require(
            all(x == Q(threshold) or (x - Q(threshold)).positive() for x in distances),
            f"contact failed for {word}",
        )
    return Q(bound) in hh


def family(gate):
    """Return exact coordinates along with words attaining the family's common bound."""
    Q = quadratic(51 if gate else 23209)
    if gate:
        p = [Q(F(40, 27))] + [Q(F(4016, 2089), F(s * 86, 2089)) for s in (1, -1)]
        v = [Q(F(43, 27))] + [Q(F(-1763, 2089), F(s * 188, 2089)) for s in (1, -1)]
    else:
        p = [Q(F(130, 93))] + [Q(F(47921, 24379), F(s * 33, 24379)) for s in (1, -1)]
        v = [Q(0, F(1, 93))] + [Q(F(s * 10428, 24379), F(-149, 24379)) for s in (1, -1)]
    base = ring(p, v, Q(1))
    result = {}
    attaining = []
    for word, offset, phases in GATE if gate else LOW:
        coords = placement(base[offset:] + base[:offset], word, phases)
        for reverse in [False, True] if gate else [False]:
            for reflect in [False, True]:
                key = word[::-1] if reverse else word
                if reverse != reflect:
                    key = key.translate(str.maketrans("01", "10"))
                if key in result:
                    continue
                result[key] = transform(coords, reverse, reflect)
                if verify(key, result[key], GATE_SQUARE if gate else LOW_SQUARE):
                    attaining.append(key)
    expected = {f"{n:04b}" for n in range(16)}
    if gate:
        expected = {w for w in expected if w[0] == w[3] and len(set(w)) > 1}
    require(set(result) == expected and attaining, "incomplete witness table")
    return result, sorted(attaining)


def witnesses(gate=True):
    """Map all 16 words to (carbon_xyz, hydrogen_xyz, H_parents) in pm, zero-based.

    C0..C5 follow the ring, C6..C9 attach at C0..C3. By default use the
    high-clearance witnesses for the six gate words. Set gate=False to
    return the original low-cutoff family throughout.
    """
    records = family(False)[0]
    if gate:
        records.update(family(True)[0])
    return {
        key: ([v.xyz() for v in c], [v.xyz() for v in h], parents)
        for key, (c, h, parents) in sorted(records.items())
    }


def flex(r):
    p = (4 + r * r) / 3
    v = (1 + 4 * p - 2 * p * p).root()
    t = r * (4 - p).root()
    d = 2 + 4 * p - p * p
    q = [p] + [(-2 * p * p + 5 * p + 8 + s * t * v) / d for s in (1, -1)]
    w = [v] + [(2 * (p - 3) * v + s * (p + 2) * t) / d for s in (1, -1)]
    return ring(q, w, Interval(SCALE, SCALE))


def blocked(u, m):
    """u is three times (test hydrogen minus opposite methyl H centroid).

    The nearest H on that rotor lies at most 60 degrees away in projection.
    Square only after handling a negative upper bound separately.
    """
    d = u.square()
    upper = (d + 8 * B**2 - 9 * EXCLUDE**2).hi
    z = u.dot(m)
    return upper < 0 or upper**2 < 8 * B**2 * SCALE * (d - z * z).lo


# First methyl j, second methyl k, optional fixed H on the same sign ray.
# If k is absent the fixed H is tested directly against the first methyl.
SELECTORS = {
    1: [(1, 2, 4), (1, 4, None), (4, 2, 1), (4, 5, 1), (4, 1, None), (1, 5, 4)],
    -1: [
        (0, 3, None),
        (3, None, 0),
        (3, None, 0),
        (3, 0, None),
        (0, None, 3),
        (0, None, 3),
    ],
}


def excluded(points, sign, shift):
    j, k, h = SELECTORS[sign][shift]
    sites = {(i + shift) % 6 for i in range(4)}
    require(
        j in sites and (k is None or (k in sites and j != k)) and h not in sites,
        "invalid contact selector",
    )

    def hydrogen(i, s):
        return points[i] * A + ray(points, i, s) * B

    def centroid3(i):
        return points[i] * (3 * A) + ray(points, i, sign) * (3 * A + B)

    # The minus ray is always a hydrogen, even on unsubstituted sites.
    if sign == 1 and (hydrogen(0, -1) - hydrogen(3, -1)).square().hi < EXCLUDE**2 * SCALE:
        return True
    m = ray(points, j, sign)
    if k is None:
        return blocked(hydrogen(h, sign) * 3 - centroid3(j), m)
    other = ray(points, k, sign)
    delta = centroid3(j) - centroid3(k)
    fixed = None if h is None else centroid3(j) - hydrogen(h, sign) * 3

    def cover(t, remaining):
        for x in transverse(points, j, m, t):
            w = x * (3 * B)
            if fixed is not None and (fixed + w).square().hi < 9 * EXCLUDE**2 * SCALE:
                return True
            if blocked(delta + w, other):
                return True
        return remaining > 0 and all(cover(part, remaining - 1) for part in t.split())

    return cover(Interval(-SCALE, SCALE) / 3, 7)


def exclusion(sign, shift):
    counts = Counter()

    def visit(r, depth):
        if excluded(flex(r), sign, shift):
            counts[depth] += 1
            return
        require(depth < 16, f"unresolved interval {r}, sign {sign}, shift {shift}")
        for part in r.split():
            visit(part, depth + 1)

    visit(Interval(0, 82 * SCALE // 100), 0)
    return {
        "sign": sign,
        "shift": shift,
        "leaves": sum(counts.values()),
        "depth": max(counts),
    }


def certificate():
    def summary(gate):
        records, attaining = family(gate)
        return {
            "words": sorted(records),
            "minimum_hh_squared_pm2": str(GATE_SQUARE if gate else LOW_SQUARE),
            "minimum_attained_by": attaining,
        }

    return {
        "low": summary(False),
        "gate": summary(True),
        "nonchair_constant_word_exclusion": {
            "cutoff_pm": EXCLUDE,
            "cases": [exclusion(s, j) for s in (1, -1) for j in range(6)],
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    print(json.dumps(certificate(), indent=2, sort_keys=True))
