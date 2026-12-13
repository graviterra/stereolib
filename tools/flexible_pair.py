"""Prove at least one side choice is missing on a fixed distance-two methyl pair.

The proof in flex-pair.tex replaces the outer neighbors by virtual H or
methyl groups. This certificate covers the resulting two ray angles and
two independent rotor phases. All comparisons use integer enclosures.
"""

import argparse
import json
from collections import Counter
from functools import cache

from flexible_six import SCALE, Interval, require

A, B = 154, 109
CC, CH = 251, 216
M = 10_000  # Lengths on the final comparison grid in 1/M pm.
CUT = 1888 * M // 10
T = 1 << 20  # Denominator of each dyadic angular parameter in [-1, 1].
ONE = Interval(SCALE, SCALE)
S, H, Q = ((k * ONE / d).root() for k, d in ((2, 3), (1, 3), (8, 9)))
ROOT3 = (3 * ONE).root()


@cache
def trig(tick, third):
    """Cosine and sine of 2 atan((tick/T)/sqrt(3)) + third * 120 degrees."""
    den = 3 * T**2 + tick**2
    c = ONE * (3 * T**2 - tick**2) / den
    s = ROOT3 * (2 * tick * T) / den
    if third == 0:
        return c, s
    return (-c - third * ROOT3 * s) / 2, (third * ROOT3 * c - s) / 2


def rounded(x):
    """Check the entire enclosure is within one grid unit of this integer."""
    p = ((x.lo + x.hi) * M + SCALE) // (2 * SCALE)
    require(
        (p - 1) * SCALE <= x.lo * M <= x.hi * M <= (p + 1) * SCALE,
        "coordinate enclosure too wide",
    )
    return p


def point(along, radial, height):
    """Coordinates in the frame v=(-S,H,0), e=(H,S,0), z=(0,0,1)."""
    return (
        rounded(-S * along + H * radial),
        rounded(H * along + S * radial),
        rounded(height),
    )


@cache
def ring_hydrogen(x, side):
    # The base angle is pi plus the parameter angle, hence the two minus signs.
    c, s = trig(x, -side)
    return point(A + ONE * B / 3, -B * Q * c, -B * Q * s)


@cache
def coefficients(t, third):
    """Components of a methyl H along v, u(f), and u'(f)."""
    c, s = trig(t, third)
    along = A + (3 * A + B + 8 * B * c) / 9
    radial = Q * (A + B * (1 - c) / 3)
    return along, radial, B * Q * s


@cache
def methyl_hydrogen(x, side, t, third):
    c, s = trig(x, side)
    along, radial, tangent = coefficients(t, third)
    return point(along, -radial * c + tangent * s, -radial * s - tangent * c)


def quartet(x, side, t):
    return (
        methyl_hydrogen(x, side, t, -1),
        methyl_hydrogen(x, side, t, 0),
        methyl_hydrogen(x, side, t, 1),
        ring_hydrogen(x, side),
    )


@cache
def displacements(w, z):
    """Outward-rounded motion bounds for ray and rotor half-widths w and z."""

    # The parameter-to-angle derivative has magnitude <= 2/sqrt(3) < 7/6.
    def up(n):
        return -((-7 * n * M) // (6 * T))

    return (up((A + B) * w + B * z),) * 3 + (up(B * w),)


def children(x, y, w):
    require(w > 0 and w % 2 == 0, "dyadic subdivision exhausted")
    p = w // 2
    for dx in (-p, p):
        for dy in (-p, p):
            yield x + dx, y + dy, p


def blocked(x, y, w, left, right, t, u, z, counts):
    """True only if every rotor pair in this box forces a short contact."""
    counts["rotor_boxes"] += 1
    first = quartet(x, left, t)
    second = quartet(y, right, u)
    motion = displacements(w, z)
    fixed = displacements(w, 0)
    retry = False
    for i, (a, b, c) in enumerate(first):
        for j, (d, e, f) in enumerate(second):
            # The second group is reflected in the plane x=0.
            square = (a + d) ** 2 + (b - e) ** 2 + (c - f) ** 2
            # Each rounded triple costs at most sqrt(3) grid units.
            limit = CUT - 4 - motion[i] - motion[j]
            if limit > 0 and square < limit**2:
                counts["short_contact_boxes"] += 1
                return True
            center = CUT - 4 - fixed[i] - fixed[j]
            if center > 0 and square < center**2:
                retry = True
    # An undecided box can never certify exclusion. Avoid more rotor
    # subdivisions when the outer angles need refinement first.
    if not retry or 4 * z < w:
        return False
    return all(
        blocked(x, y, w, left, right, i, j, p, counts) for i, j, p in children(t, u, z)
    )


def cover(x, y, w, depth, counts):
    """For each outer box prove that one of four side choices is impossible."""
    counts["ray_boxes"] += 1
    counts["max_depth"] = max(depth, counts["max_depth"])
    m = -1 if x < 0 else 1
    n = -1 if y < 0 else 1
    for left, right in ((m, n), (-m, n), (m, -n), (-m, -n)):
        if blocked(x, y, w, left, right, 0, 0, T, counts):
            counts["covered_ray_boxes"] += 1
            return
    require(depth < 16, f"unresolved outer angles at ticks {(x, y, w)}")
    for i, j, p in children(x, y, w):
        cover(i, j, p, depth + 1, counts)


def certificate():
    loss = B * (A - B)
    require((CH**2 - loss) * M**2 > CUT**2, "one shortened bond")
    require((CC**2 - 2 * loss) * M**2 > CUT**2, "two shortened bonds")
    counts = Counter()
    cover(0, 0, T, 0, counts)
    return {
        "cc_pm": CC,
        "ch_pm": CH,
        "hh_pm": "188.8",
        "loss_per_shortening_pm2": loss,
        **counts,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    print(json.dumps(certificate(), indent=2, sort_keys=True))
