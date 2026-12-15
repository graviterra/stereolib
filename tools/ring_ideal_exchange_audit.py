"""Exact two-frame exchange optima for the ideal tetrahedral 72-carbon ring.

Use integer coefficients in the ordered real tower sqrt(2), sqrt(3), H.
H is the positive square root specified by RAD below. The eight coordinates
are in order 1, sqrt(2), sqrt(3), sqrt(6), H, H sqrt(2), H sqrt(3), H sqrt(6).
An xyz row has three such integers and common denominator DEN in angstroms.
This model fixes the carbon and hydrogen bond lengths to 154/100 and 109/100.
No decimal coordinate generation or approximate comparisons enter the audit.
For each reported pair (a,b) the costs are |sqrt(a)-sqrt(b)|/DEN and
|a-b|/DEN^2 for ordinary length and squared length respectively. The
adjacent-block transfer proof is in universal-gauge-ideal.md.
"""

import json
from collections.abc import Callable
from functools import cache
from itertools import combinations, product
from typing import TypeAlias

if __package__:
    from . import ring_bottleneck_audit as bottleneck
    from . import ring_exchange_audit as exchange
else:
    import ring_bottleneck_audit as bottleneck
    import ring_exchange_audit as exchange

check = bottleneck.check
F: TypeAlias = tuple[int, ...]
Point: TypeAlias = tuple[F, F, F]
Frame: TypeAlias = list[Point]
Gap: TypeAlias = tuple[F, F]
Pair: TypeAlias = tuple[int, int]

D = 276
DEN = 200 * D * D
ZERO = (0,) * 8
R2 = (0, 1, 0, 0, 0, 0, 0, 0)
R3 = (0, 0, 1, 0, 0, 0, 0, 0)
R6 = (0, 0, 0, 1, 0, 0, 0, 0)
H = (0, 0, 0, 0, 1, 0, 0, 0)
RAD = (-10731, 8604, -6816, 4764)
Y = (-66, 42, -30, 17, 0, 0, 0, 0)


def constant(n: int) -> F:
    return (n, 0, 0, 0, 0, 0, 0, 0)


def scale(n: int, x: F) -> F:
    return tuple(n * a for a in x)


def add(x: F, y: F) -> F:
    return tuple(a + b for a, b in zip(x, y, strict=True))


def sub(x: F, y: F) -> F:
    return tuple(a - b for a, b in zip(x, y, strict=True))


def mul4(x: F, y: F) -> F:
    a, b, c, d = x
    e, f, g, h = y
    return (
        a * e + 2 * b * f + 3 * c * g + 6 * d * h,
        a * f + b * e + 3 * (c * h + d * g),
        a * g + c * e + 2 * (b * h + d * f),
        a * h + d * e + b * g + c * f,
    )


def mul(x: F, y: F) -> F:
    a, b = x[:4], x[4:]
    c, d = y[:4], y[4:]
    return add(mul4(a, c), mul4(RAD, mul4(b, d))) + add(mul4(a, d), mul4(b, c))


def sq(x: F) -> F:
    a, b = x[:4], x[4:]
    return add(mul4(a, a), mul4(RAD, mul4(b, b))) + scale(2, mul4(a, b))


def sgn(x: int) -> int:
    return (x > 0) - (x < 0)


def sign2(a: int, b: int) -> int:
    if a * b >= 0:
        return sgn(a + b)
    return sgn(a) * sgn(a * a - 2 * b * b)


def sign4(x: F) -> int:
    a, b, c, d = x
    p, q = sign2(a, b), sign2(c, d)
    if p * q >= 0:
        return p or q
    return p * sign2(a * a + 2 * b * b - 3 * c * c - 6 * d * d, 2 * a * b - 6 * c * d)


def sign(x: F) -> int:
    """For opposite signs compare the squared magnitudes, recursively."""
    a, b = x[:4], x[4:]
    p, q = sign4(a), sign4(b)
    if p * q >= 0:
        return p or q
    return p * sign4(sub(mul4(a, a), mul4(RAD, mul4(b, b))))


def plus(p: Point, q: Point) -> Point:
    return add(p[0], q[0]), add(p[1], q[1]), add(p[2], q[2])


def minus(p: Point, q: Point) -> Point:
    return sub(p[0], q[0]), sub(p[1], q[1]), sub(p[2], q[2])


def times(n: int, p: Point) -> Point:
    return scale(n, p[0]), scale(n, p[1]), scale(n, p[2])


def dot(p: Point, q: Point) -> F:
    return add(add(mul(p[0], q[0]), mul(p[1], q[1])), mul(p[2], q[2]))


def cross(p: Point, q: Point) -> Point:
    a, b, c = p
    d, e, f = q
    return (
        sub(mul(b, f), mul(c, e)),
        sub(mul(c, d), mul(a, f)),
        sub(mul(a, e), mul(b, d)),
    )


def rotate(x: F, y: F) -> tuple[F, F]:
    """One clockwise 15-degree turn for axes scaled by four."""

    def fourth(v: F) -> F:
        check(all(c % 4 == 0 for c in v), "nonintegral direction")
        return tuple(c // 4 for c in v)

    c, s = add(R6, R2), sub(R6, R2)
    return fourth(add(mul(c, x), mul(s, y))), fourth(sub(mul(c, y), mul(s, x)))


def backbone() -> Frame:
    # S and T are 69 cos(delta), 69 sin(delta). Verify 69*y = Y
    # from the junction dot product and 69*h = H from unit length.
    s, t = scale(23, R6), scale(23, R3)
    c, f = add(R6, R2), sub(R6, R2)
    co = sub(mul(s, c), mul(t, f))
    si = add(mul(t, c), mul(s, f))
    check(
        sign(si) > 0 and add(mul(s, co), mul(Y, si)) == constant(4 * 69**2 // 3),
        "gap direction",
    )
    check(sign4(RAD) > 0 and add(sq(Y), sq(H)) == sq(t), "lift height")
    out: Frame = []
    p = (ZERO, ZERO, ZERO)
    x, y = constant(4), ZERO
    for _ in range(12):
        for w in (scale(-1, t), t) * 2:
            out.append(p)
            p = plus(p, (sub(mul(s, x), mul(w, y)), add(mul(s, y), mul(w, x)), ZERO))
        x, y = rotate(x, y)
        out.append(p)
        forward = (mul(s, x), mul(s, y), ZERO)
        offset = (scale(-1, mul(Y, y)), mul(Y, x), scale(4, H))
        out.append(plus(plus(p, forward), offset))
        p = plus(p, times(2, forward))
        x, y = rotate(x, y)
    check(
        p == out[0] and (x, y) == (constant(4), ZERO) and len(out) == 72, "ring closure"
    )
    return out


def complete(carbons: Frame) -> Frame:
    # Before rescaling U,V have length D, the C-C unit denominator.
    atoms = [times(308 * D, p) for p in carbons]
    for i, p in enumerate(carbons):
        u = minus(carbons[i - 1], p)
        v = minus(carbons[(i + 1) % 72], p)
        normal = cross(u, v)
        z = (mul(R3, normal[0]), mul(R3, normal[1]), mul(R3, normal[2]))
        midpoint = times(-D, plus(u, v))
        a = plus(midpoint, z)
        b = minus(midpoint, z)
        # Scale each of the four directions to length 2 D^2.
        directions = [times(2 * D, u), times(2 * D, v), a, b]
        check(all(dot(d, d) == constant(4 * D**4) for d in directions), "unit bond")
        check(
            all(
                scale(3, dot(l, r)) == constant(-4 * D**4)
                for l, r in combinations(directions, 2)
            ),
            "tetrahedral angle",
        )
        atoms.extend((plus(atoms[i], times(109, a)), plus(atoms[i], times(109, b))))
    return atoms


def frames() -> tuple[Frame, Frame]:
    return ideal(0), ideal(1)


def squared(p: Point, q: Point) -> F:
    x, y, z = minus(p, q)
    return add(add(sq(x), sq(y)), sq(z))


@cache
def difference(gap: Gap) -> F:
    a, b = gap
    delta = sub(a, b)
    return delta if sign(delta) >= 0 else scale(-1, delta)


@cache
def radicals(gap: Gap) -> tuple[F, F]:
    a, b = gap
    return add(a, b), mul(a, b)


def compare_length(x: Gap, y: Gap) -> int:
    """Compare |sqrt(a)-sqrt(b)| with |sqrt(c)-sqrt(d)| by two squarings."""
    sx, px = radicals(x)
    sy, py = radicals(y)
    t = sub(sx, sy)
    if sign(t) < 0:
        return -compare_length(y, x)
    u = sq(t)
    w = sub(scale(4, sub(px, py)), u)
    if sign(w) < 0:
        return 1
    return sign(sub(scale(16, mul(u, py)), sq(w)))


def compare_squared(x: Gap, y: Gap) -> int:
    return sign(sub(difference(x), difference(y)))


def floor_ticks(gap: Gap, metric: str) -> int:
    """Exact floor in units of 10^(-12) angstrom or angstrom squared."""

    def allowed(k: int) -> bool:
        if metric == "squared":
            return (
                sign(
                    sub(scale(bottleneck.TICKS, difference(gap)), constant(k * DEN**2))
                )
                >= 0
            )
        x, y = gap
        actual = scale(bottleneck.TICKS**2, x), scale(bottleneck.TICKS**2, y)
        return compare_length(actual, (constant((k * DEN) ** 2), ZERO)) >= 0

    lo, hi = 0, 1
    while allowed(hi):
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if allowed(mid):
            lo = mid
        else:
            hi = mid
    return lo


RADII = (2, 3, 4, 5, 6, 7, 8, 38)
Compare: TypeAlias = Callable[[Gap, Gap], int]
Vector: TypeAlias = dict[int, Gap]
ZERO_GAP = (ZERO, ZERO)


def mirror(p: Point) -> Point:
    return p[0], p[1], scale(-1, p[2])


def group(i: int) -> int:
    """Blocks 0..11 carry lift bits. Groups 12..23 are planar midpoints."""
    site = exchange.parent(i)
    if site % 6 == 2:
        return 12 + site // 6
    return ((site - 3) % 72) // 6


def ideal(word: int) -> Frame:
    check(0 <= word < 4096, "expected a 12-bit lift word")
    c = backbone()
    for j in range(12):
        if word >> j & 1:
            i = 6 * j + 5
            c[i] = mirror(c[i])
    return complete(c)


def transport(frame: Frame) -> None:
    """Check the local actions generating every sign word and cell shift."""
    # A hydrogen pair uses only its parent and two neighboring carbons.
    # Among these three there is at most one lift, in the same group.
    for i in range(72):
        for j in ((i - 1) % 72, i, (i + 1) % 72):
            if j % 6 == 5:
                check(group(i) == j // 6, "dependence on another lift")
    for i, p in enumerate(frame):
        # A cell shift is an exact clockwise 30-degree turn plus translation.
        k = (i + 6) % 72 if i < 72 else 72 + (i - 72 + 12) % 144
        x, y, z = p
        twice = add(mul(R3, x), y), sub(mul(R3, y), x), scale(2, z)
        check(times(2, minus(frame[k], frame[6])) == twice, "cyclic equivalence")
        if exchange.parent(i) % 6 in (1, 2, 3):
            check(mirror(p) == frame[i if i < 72 else i ^ 1], "midpoint exchange")
    for j in range(12):
        other = ideal(1 << j)
        for i, p in enumerate(frame):
            partner = i if i < 72 else i ^ 1
            target = mirror(frame[partner]) if group(i) == j else p
            check(other[i] == target, "single lift transport")


def envelope(frame: Frame, wide: bool = False) -> dict[int, dict[Gap, Pair]]:
    """Every pair in any comparison changes by zero or its reflection gap.

    For each site in a five-carbon block, exchange its hydrogen labels
    precisely when its lift bit changes. At a midpoint, choose either bit.
    After that relabelling the atom coordinates have been reflected or
    retained as a group. Reindex both frames by the first sign word's
    hydrogen relabelling, preserving graph distance and the two groups.
    """
    out: dict[int, dict[Gap, Pair]] = {r: {} for r in RADII}
    for i, j in combinations(range(len(frame)), 2):
        # From radius five the squared optimum also allows the outer
        # planar sites to reflect independently.
        independent = wide and any(exchange.parent(k) % 6 in (1, 3) for k in (i, j))
        if group(i) == group(j) and not independent:
            continue
        r = next(r for r in RADII if r >= exchange.hops(i, j))
        p, q = frame[i], frame[j]
        d, e = squared(p, q), squared(p, mirror(q))
        if d != e:
            out[r][(d, e)] = (i, j)
    return out


def upper(candidates: dict[int, dict[Gap, Pair]], cmp: Compare) -> Vector:
    gap = ZERO_GAP
    result = {}
    for r, block in candidates.items():
        for pair in block:
            if cmp(pair, gap) > 0:
                gap = pair
        result[r] = gap

    return result


# Restrict to neighboring blocks 0 and 1, including their common midpoint.
# Bit m in an integer denotes membership of assignment m in a set. A bit
# at position j of assignment m chooses the exchange at carbon j+3.
SITES = range(3, 14)
WORDS = range(1 << len(SITES))
FULL = (1 << len(WORDS)) - 1
ONES = {i: sum(1 << m for m in WORDS if m >> (i - 3) & 1) for i in SITES}
PATCH = [i for i in exchange.ATOMS if exchange.parent(i) in SITES]
Local: TypeAlias = dict[Pair, F]
Tests: TypeAlias = dict[tuple[int, Gap], int]


def local(word: int) -> Local:
    pose = ideal(word)
    return {(i, j): squared(pose[i], pose[j]) for i, j in combinations(PATCH, 2)}


def tests(left: Local, right: Local) -> Tests:
    """Group assignments having the same gap in at least one local reading."""
    out: Tests = {}
    for (i, j), d in left.items():
        sites = {exchange.parent(a) for a in (i, j) if a >= 72}
        for bits in product((0, 1), repeat=len(sites)):
            swapped = set()
            masks = FULL
            for k, b in zip(sorted(sites), bits, strict=True):
                if b:
                    swapped.add(k)
                    masks &= ONES[k]
                else:
                    masks &= ~ONES[k]
            a, b = exchange.swap(i, swapped), exchange.swap(j, swapped)
            e = right[min(a, b), max(a, b)]
            key = exchange.hops(i, j), (d, e)
            out[key] = out.get(key, 0) | masks
    return out


def allowed(table: Tests, r: int, limit: Gap, cmp: Compare) -> tuple[int, int]:
    """Masks whose every reading has error strictly below, or at most, limit."""
    strict = closed = FULL
    for (hops, gap), words in table.items():
        if hops > r:
            continue
        c = cmp(gap, limit)
        if c >= 0:
            strict &= ~words
        if c > 0:
            closed &= ~words
    return strict, closed


Matrix: TypeAlias = tuple[int, int, int, int]
CUT: Matrix = (8, 0, 0, 0)
LEVEL: Matrix = (8, 4, 4, 2)
SLOPE: Matrix = (8, 4, 4, 0)


def transfer(a: int, b: int) -> Matrix:
    """Two adjacent lift bits per word. Row and column are excess swaps."""
    if (a ^ b) in (1, 2):
        return CUT
    return LEVEL if a in (0, 3) else SLOPE


def count_eight(first: int, second: int) -> int:
    """Number of optimal masks for squared distance at radius eight."""
    check(0 <= first < 4096 and 0 <= second < 4096, "expected 12-bit words")
    if first ^ second in (0, 4095):
        return 1
    a, b, c, d = 1, 0, 0, 1
    for j in range(12):
        x, y = [(w >> j & 1) + 2 * (w >> ((j + 1) % 12) & 1) for w in (first, second)]
        p, q, r, s = transfer(x, y)
        a, b, c, d = a * p + b * r, a * q + b * s, c * p + d * r, c * q + d * s
    return a + d


def radius_eight(a: int, b: int, block: int, matches: int) -> None:
    # In local bit indices 0..10, force the exterior neighbors 1 and 9
    # of the two lifts. Adjacent patches then also force sites 3 and 7.
    outer = (1 << 1) | (1 << 9)
    prescribed = outer | (1 << 3) | (1 << 7)
    valid = set()
    for m in WORDS:
        if matches >> m & 1:
            z = m ^ block
            check(not (z & outer), "unforced outer neighbor")
            if not (z & prescribed):
                valid.add(z)
    # Bits 0,10 belong to triples counted in neighboring windows.
    # Their choice must have no effect on this window's validity.
    counts = [0] * 4
    for z in valid:
        check(z ^ 1 in valid and z ^ 1024 in valid, "outer dependency")
        if not (z & 1025):
            counts[2 * (z >> 2 & 1) + (z >> 8 & 1)] += 1
    check(tuple(counts) == transfer(a, b), "transfer coefficients")


def coverage() -> None:
    # Any extra flip beyond the wider planar freedom is at a lift.
    # All radius-eight readings affected by such flips lie in a patch.
    for i in exchange.ATOMS:
        if i < 72 or exchange.parent(i) % 6 != 5:
            continue
        for j in exchange.ATOMS:
            if exchange.hops(i, j) <= 8:
                check(
                    any(
                        all((exchange.parent(k) - start) % 72 < 11 for k in (i, j))
                        for start in range(3, 72, 6)
                    ),
                    "missing lift reading",
                )


def boundaries(length: Vector, area: Vector) -> dict[str, object]:
    """Exhaust all boundary templates independently of global assignments.

    The ordered pair of lift signs in each of the two frames has four
    possibilities. The cases where the relative changes disagree form
    the eight templates that enforce a strictly positive lower bound.
    """
    distances = [local(i) for i in range(4)]
    positive = 0
    for a, b in product(range(4), repeat=2):
        table = tests(distances[a], distances[b])
        xor = a ^ b
        # At radius three the joint candidate bound already forces every
        # non-midpoint bit, even if these two blocks have the same change.
        block = (31 if xor & 1 else 0) | (31 << 6 if xor & 2 else 0)
        expected = (1 << block) | (1 << (block | 32))
        central = (1 << 1) | (1 << 2) | (1 << 3) | (1 << 7) | (1 << 8) | (1 << 9)
        wider = sum(1 << m for m in WORDS if not ((m ^ block) & central))
        if xor in (0, 3):
            _, exact = allowed(table, 3, ZERO_GAP, compare_length)
            check(
                exact == 1 << (0 if xor == 0 else len(WORDS) - 1),
                "zero tolerance masks",
            )
        else:
            positive += 1
        for limits, cmp in ((length, compare_length), (area, compare_squared)):
            for r in RADII:
                strict, closed = allowed(table, r, limits[r], cmp)
                if xor in (1, 2):
                    check(strict == 0, "local improvement")
                if r == 2:
                    check(closed == FULL, "radius-two dependence")
                elif cmp is compare_length or r <= 4:
                    check(closed == expected, "five-site rule")
                elif r <= 7:
                    check(closed == wider, "three-site rule")
                elif r == 8:
                    radius_eight(a, b, block, closed)
            if cmp is compare_squared:
                _, nine = allowed(table, 9, limits[8], cmp)
                # Both neighbors of each lift are forced by the radius-eight
                # conditions on neighboring patches.
                neighbor = central ^ (1 << 2) ^ (1 << 8)
                consistent = sum(1 << m for m in WORDS if not ((m ^ block) & neighbor))
                check(nine & consistent == wider, "radius nine")
    return {
        "ordered_boundary_templates": 16,
        "nonconstant_templates": positive,
        "assignments_per_template": len(WORDS),
        "atoms_per_template": len(PATCH),
    }


def report(limits: Vector, metric: str) -> dict[str, object]:
    return {
        str(r): {"floor_ticks": floor_ticks(gap, metric), "squared_numerators": gap}
        for r, gap in limits.items()
    }


def audit() -> bottleneck.Report:
    base = ideal(0)
    transport(base)
    candidates = envelope(base)
    length = upper(candidates, compare_length)
    area = upper(candidates, compare_squared)
    for limits, cmp in ((length, compare_length), (area, compare_squared)):
        check(cmp(limits[2], ZERO_GAP) == 0 and cmp(limits[3], ZERO_GAP) > 0, "onset")
        check(cmp(limits[8], limits[38]) == 0, "plateau")
    wide = upper(envelope(base, wide=True), compare_squared)
    for r in RADII:
        if r >= 5:
            check(compare_squared(wide[r], area[r]) == 0, "wide reflection bound")
    coverage()
    proof = boundaries(length, area)
    return {
        "basis": ["1", "sqrt2", "sqrt3", "sqrt6", "H", "H sqrt2", "H sqrt3", "H sqrt6"],
        "H_squared": RAD,
        "coordinate_denominator": DEN,
        "ticks_per_unit": bottleneck.TICKS,
        "sign_words": 1 << 12,
        "classes_up_to_reversal": 1 << 11,
        "controls": proof,
        "constant_xor": {
            "both_optima": 0,
            "joint_mask": "all bits equal to common XOR",
        },
        "nonconstant_xor": {
            "length": report(length, "length"),
            "squared": report(area, "squared"),
            "joint_masks": 1 << 12,
            "squared_masks_radii_5_6_7_and_9_to_38": 1 << 36,
            "squared_radius_8": {
                "cut": CUT,
                "level": LEVEL,
                "slope": SLOPE,
                "single_flip_from_zero": count_eight(0, 1),
                "alternating_flips_from_zero": count_eight(0, 1365),
            },
            "free_swaps": [i for i in range(72) if group(i) >= 12],
            "forced_swaps": "sites 6j+3 through 6j+7 modulo 72 use bit j of XOR",
            "lift_sites": [6 * j + 5 for j in range(12)],
        },
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
