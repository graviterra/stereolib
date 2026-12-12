"""Certify 2n independent arms on 12n carbons for 2 <= n <= 6.

Uses the geometry and integer intervals of check_independent_polyene_arms.
Each row contains two fixed half-angle tangents, a bracket centre for the
third (all in ten-thousandths), and the sign of the final transverse term.
"""

from fractions import Fraction
from itertools import combinations
from math import isqrt

from check_independent_polyene_arms import (
    COSCALE,
    EIGHTHS,
    HALF,
    ONE,
    SCALE,
    THIRD,
    ZERO,
    Interval,
    add,
    dot,
    iv,
    lower,
    rotate,
    sector,
    turn,
)

TEMPLATES = {
    2: ((-2132, -6317, 12802, -1), (2895, -10650, -631, -1)),
    3: ((425, -4781, 9839, -1), (568, -4832, 1827, 1)),
    4: ((1138, -10525, 4182, -1), (547, 7882, 1561, -1)),
    5: ((-2099, -13874, 3672, -1), (1934, -8900, 354, 1)),
    6: ((-607, 8225, 1308, -1), (1797, 8886, -3327, -1)),
}


def heading(n):
    """(cos(pi/n), sin(pi/n), 0) via the exact special angles."""
    cosine = {
        2: ZERO,
        3: HALF,
        4: iv(2).sqrt() * HALF,
        5: (ONE + iv(5).sqrt()) * iv("0.25"),
        6: COSCALE,
    }[n]
    return cosine, (ONE - cosine * cosine).sqrt(), ZERO


def arm(m, template):
    t2, t3, center, sign = template
    d, b = (HALF, ZERO, COSCALE), (COSCALE, ZERO, -HALF)
    first = [d]
    for t in (t2, t3):
        d, b = turn(d, b, iv(Fraction(t, 10000)))
        first.append(d)

    def extend(t):
        fourth, _ = turn(d, b, t)
        steps = first + [fourth]
        z = -sum((v[2] for v in steps), ZERO)
        y = iv(sign) * (EIGHTHS - z * z).sqrt()
        c, s, _ = m
        fifth = (c * THIRD - s * y, s * THIRD + c * y, z)
        return dot(fourth, fifth) - THIRD, steps + [fifth]

    def side(t):
        value, _ = extend(iv(t))
        assert value.lo > 0 or value.hi < 0
        return value.lo > 0

    lo, hi = (Fraction(center + delta, 10000) for delta in (-50, 50))
    left = side(lo)
    assert side(hi) != left
    for _ in range(64):
        mid = (lo + hi) / 2
        if side(mid) == left:
            lo = mid
        else:
            hi = mid
    # The final bracket suffices. The interval evaluation proves continuity
    # throughout it by checking all denominators and square-root arguments.
    assert side(lo) != side(hi)
    residual, steps = extend(Interval(iv(lo).lo, iv(hi).hi))
    assert residual.lo <= 0 <= residual.hi
    return steps


def small_sector(n):
    """Return this sector, the next sector and the midpoint displacement."""
    m = heading(n)
    return sector(m, [arm(m, template) for template in TEMPLATES[n]])


def certify(n):
    here, there, delta = small_sector(n)
    u, v, _ = heading(n)
    c, s = u * u - v * v, (u + u) * v
    atoms = here + there
    previous = there
    for _ in range(2, n):
        previous = [(j + 12, h, add(delta, rotate(p, c, s))) for j, h, p in previous]
        atoms.extend(previous)
    assert len(atoms) == 34 * n
    assert max(a.hi - a.lo for _, _, p in atoms for a in p) * 10**13 < SCALE
    minima = [100 * SCALE**2] * 3
    for (j, h, p), (k, g, q) in combinations(atoms, 2):
        sep = abs(j - k)
        if min(sep, 12 * n - sep) + h + g >= 4:
            value = lower(p, q, j // 6 != k // 6)
            minima[h + g] = min(minima[h + g], value)
    for sq, threshold in zip(minima, (340, 240, 200), strict=True):
        assert sq * 100**2 > (threshold * SCALE) ** 2
    return [isqrt(sq * 10**8) // SCALE for sq in minima]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    print("C-C, C-H and H-H lower bounds in 0.0001 angstrom units.")
    for n in range(2, 7):
        print(f"n={n}", *certify(n))
