"""Reproduce the five-variable exclusion in packing/lower.md.

This is a computer-assisted inequality proof for the subdivided K3,3 packing
problem. All bounds use integers, including the local derivative test. See
the paper for the geometric reduction, equality identities and directions
of monotonicity. No input, numerical optimizer or external package is needed.
"""

from __future__ import annotations

import json
from collections import Counter
from dataclasses import dataclass
from math import isqrt

SCALE = 10**18


@dataclass(frozen=True, slots=True)
class Interval:
    """Closed interval [lo, hi] / SCALE, with outward rounding."""

    lo: int
    hi: int

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError("empty interval")

    def __add__(self, other: Interval) -> Interval:
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: Interval) -> Interval:
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: Interval) -> Interval:
        ends = (
            self.lo * other.lo,
            self.lo * other.hi,
            self.hi * other.lo,
            self.hi * other.hi,
        )
        return Interval(min(ends) // SCALE, -(-max(ends) // SCALE))

    def __truediv__(self, other: Interval) -> Interval:
        if other.lo <= 0:
            raise ValueError("denominator must be positive throughout")
        low = self.lo * SCALE // (other.lo if self.lo < 0 else other.hi)
        high = -(-self.hi * SCALE // (other.hi if self.hi < 0 else other.lo))
        return Interval(low, high)

    def sqrt(self) -> Interval:
        if self.lo < 0:
            raise ValueError("negative radicand")
        lower = isqrt(self.lo * SCALE)
        upper = isqrt(self.hi * SCALE)
        return Interval(lower, upper + int(upper * upper < self.hi * SCALE))


def number(n: int) -> Interval:
    return Interval(n * SCALE, n * SCALE)


ZERO, ONE, TWO, THREE, FOUR = map(number, range(5))
W = ((number(4751) - number(13) * number(133033).sqrt()) / number(162)).sqrt()
U = number(8) / THREE + W / TWO
L = U - W
T = number(92) / number(27)
SPAN = Interval(L.lo, U.hi)
RADIUS = Interval(ONE.lo, 9 * SCALE // 2)
Box = tuple[Interval, Interval, Interval, Interval, Interval]


@dataclass(frozen=True, slots=True)
class Dual:
    """One partial derivative, enclosed together with the function value."""

    value: Interval
    slope: Interval = ZERO

    def __add__(self, other: Dual) -> Dual:
        return Dual(self.value + other.value, self.slope + other.slope)

    def __sub__(self, other: Dual) -> Dual:
        return Dual(self.value - other.value, self.slope - other.slope)

    def __mul__(self, other: Dual) -> Dual:
        return Dual(
            self.value * other.value,
            self.slope * other.value + self.value * other.slope,
        )

    def __truediv__(self, other: Dual) -> Dual:
        ratio = self.value / other.value
        return Dual(ratio, (self.slope - ratio * other.slope) / other.value)

    def sqrt(self) -> Dual:
        root = self.value.sqrt()
        return Dual(root, self.slope / (TWO * root))


def length(s, x, d, four=FOUR):
    """Transverse length for squared distances s, x, d."""
    a = s + d - x
    return (s - a * a / (four * d)).sqrt()


def dot(s, t, x, y, d, u=U, four=FOUR):
    """Least possible transverse dot product, taking the outer span at U."""
    return ((s - x) * (t - y) / d + s + t + x + y - d - u - u) / four


def sine(cosine, one=ONE):
    return (one - cosine * cosine).sqrt()


def sine_sum(a, b, one=ONE):
    return a * sine(b, one) + b * sine(a, one)


def local_region() -> Box:
    margin = SCALE // 1000
    small = Interval(ONE.lo, ONE.hi + margin)
    large = Interval(T.lo - margin, T.hi + margin)
    short = Interval(L.lo, L.hi + margin)
    long = Interval(U.lo - margin, U.hi)
    return small, large, short, short, long


def partials(box: Box, index: int) -> tuple[Interval, Interval]:
    """Enclose partials of B and 2B + G. No clipping is active locally."""
    s, t, x, y, d = (Dual(v, ONE if i == index else ZERO) for i, v in enumerate(box))
    one, four, l, u = map(Dual, (ONE, FOUR, L, U))

    def gap(i: Dual, j: Dual, a: Dual, b: Dual, k: Dual) -> Dual:
        return dot(i, j, a, b, k, u, four) / (
            length(i, a, k, four) * length(j, b, k, four)
        )

    def allowed(i: Dual, a: Dual) -> Dual:
        return (i + a - d) / (four * (one - d / four).sqrt() * length(i, a, d, four))

    p, q = gap(s, t, x, y, d), gap(t, one, y, l, u)
    r, z = gap(s, one, x, l, u), gap(one, one, l, l, u)
    a, b = allowed(s, x), allowed(t, y)
    for cosine, cap in ((p, 2), (q, 8), (r, 8), (z, 8), (a, 1), (b, 1)):
        if cosine.value.hi * cap >= SCALE:
            raise ArithmeticError("clipping may activate in derivative test")
    budget = sine_sum(p, q, one) + sine_sum(r, z, one)
    bridge = p - a * b + sine(a, one) * sine(b, one)
    return budget.slope, (budget + budget + bridge).slope


def check_derivatives(box: Box) -> None:
    for index in range(5):
        first, second = partials(box, index)
        for derivative, positive in ((first, index != 4), (second, index in (0, 2, 3))):
            if derivative.lo <= 0 if positive else derivative.hi >= 0:
                raise ArithmeticError(f"uncertified derivative in coordinate {index}")


def low(a: Interval) -> Interval:
    return Interval(a.lo, a.lo)


def high(a: Interval) -> Interval:
    return Interval(a.hi, a.hi)


def gap_bound(
    s: Interval, t: Interval, x: Interval, y: Interval, d: Interval, cap: int
) -> Interval:
    """Lower cosine bound for a gap, clipped at 1/cap."""
    c = dot(low(s), low(t), low(x), low(y), high(d))
    # The dot product and the two lengths increase in the radii and
    # mixed distances and decrease in d. Select lengths by numerator sign.
    choose, axis = (low, high) if c.lo < 0 else (high, low)
    product = length(choose(s), choose(x), axis(d)) * length(
        choose(t), choose(y), axis(d)
    )
    bound = min((c / product).lo, SCALE // cap)
    if not -13 * SCALE < 100 * bound <= 50 * SCALE:
        raise ArithmeticError("gap angle outside the verified sine range")
    return Interval(bound, bound)


def allowed_bound(s: Interval, x: Interval, d: Interval) -> Interval:
    """Upper cosine bound for a forbidden half-angle, clipped at one."""
    s, x = high(s), high(x)
    value = (s + x - low(d)) / (
        FOUR * (ONE - high(d) / FOUR).sqrt() * length(s, x, high(d))
    )
    bound = high(value) if value.hi < SCALE else ONE
    if not 0 < bound.lo <= bound.hi <= SCALE:
        raise ArithmeticError("bridge half-angle outside the verified range")
    return bound


def classify(box: Box, local: Box, z: Interval) -> str | None:
    s, t, x, y, d = box
    if s.lo > t.hi:
        return "order"
    s = Interval(s.lo, min(s.hi, t.hi))
    t = Interval(max(t.lo, s.lo), t.hi)
    if all(b.lo <= a.lo and a.hi <= b.hi for a, b in zip((s, t, x, y, d), local)):
        return "local"
    p = gap_bound(s, t, x, y, d, 2)
    q = gap_bound(t, ONE, y, L, U, 8)
    r = gap_bound(s, ONE, x, L, U, 8)
    if (sine_sum(p, q) + sine_sum(r, z)).lo > 0:
        return "budget"
    a, b = allowed_bound(s, x, d), allowed_bound(t, y, d)
    if (p - a * b + sine(a) * sine(b)).lo > 0:
        return "bridge"
    return None


def bisect(box: Box) -> tuple[Box, Box]:
    weights = (1, 1, 2, 2, 2)
    i = max(range(5), key=lambda j: weights[j] * (box[j].hi - box[j].lo))
    a, b = box[i].lo, box[i].hi
    m = (a + b) // 2
    if not a < m < b:
        raise ArithmeticError(f"unresolved box {box}")
    return tuple(
        box[:i] + (piece,) + box[i + 1 :] for piece in (Interval(a, m), Interval(m, b))
    )


def verify() -> dict:
    local = local_region()
    check_derivatives(local)
    z = gap_bound(ONE, ONE, L, L, U, 8)
    counts = Counter()
    stack = [(RADIUS, RADIUS, SPAN, SPAN, SPAN)]
    while stack:
        box = stack.pop()
        case = classify(box, local, z)
        if case is None:
            stack.extend(bisect(box))
        else:
            counts[case] += 1
    return {
        "scale": SCALE,
        "width_bracket": [W.lo, W.hi],
        "leaves": dict(counts),
        "total": sum(counts.values()),
    }


if __name__ == "__main__":
    print(json.dumps(verify(), sort_keys=True))
