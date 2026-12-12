"""Exact interval proof for 2n independent carbon arms on a 12n-carbon ring.

For n >= 7 the two templates work uniformly in x = sin(pi/n). The
polynomials only locate sign brackets. Every inference uses the same
outward-rounded integer intervals as check_tether_existence. No external
libraries, optimization, coordinates from a file or molecular toolkit.
"""

from fractions import Fraction
from itertools import combinations, product
from math import isqrt

from check_tether_existence import ONE, SCALE, ZERO, Interval

iv = Interval.enclose
L = iv("1.50")
HALF = iv("0.5")
THIRD = iv(Fraction(1, 3))
EIGHTHS = iv(Fraction(8, 9))
BEND = EIGHTHS.sqrt()
COSCALE = iv(3).sqrt() * HALF
E = (ONE, ZERO, ZERO)
# Half-angle tangents for turns two and three, followed by a polynomial
# predicting the half-angle tangent of turn four, scaled by a million.
ARMS = (
    ("0", "0.825", (89068, 368433, -1007196, 2010720, -3189607, 3480089, -1823296)),
    (
        "0.2",
        "-1.22",
        (
            -167438,
            84411,
            391120,
            -5967049,
            99801763,
            -922778953,
            5269460659,
            -18722450200,
            40425505187,
            -48566030089,
            24974739065,
        ),
    ),
)


def add(u, v):
    return tuple(a + b for a, b in zip(u, v, strict=True))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def scale(t, u):
    return tuple(t * a for a in u)


def dot(u, v):
    return sum((a * b for a, b in zip(u, v, strict=True)), ZERO)


def cross(u, v):
    return tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))


def turn(d, b, t):
    """Advance a unit tangent d and a perpendicular unit vector b."""
    den = (ONE + t * t).reciprocal()
    c, s = (ONE - t * t) * den, (t + t) * den
    normal = add(scale(c, b), scale(s, cross(d, b)))
    return add(scale(THIRD, d), scale(BEND, normal)), sub(
        scale(BEND, d), scale(THIRD, normal)
    )


def prefix(i):
    d, b = (HALF, ZERO, COSCALE), (COSCALE, ZERO, -HALF)
    steps = [d]
    for t in ARMS[i][:2]:
        d, b = turn(d, b, iv(t))
        steps.append(d)
    return steps, b


PREFIX = tuple(prefix(i) for i in range(2))


def bracket(i, x):
    total = 0
    for coeff in reversed(ARMS[i][2]):
        total = total * x + coeff
    center = total / 10**6
    return center - Fraction(1, 2000), center + Fraction(1, 2000)


def extend(i, m, t):
    first, b = PREFIX[i]
    fourth, _ = turn(first[-1], b, t)
    steps = first + [fourth]
    z = -sum((d[2] for d in steps), ZERO)
    y = (EIGHTHS - z * z).sqrt()
    if i == 0:
        y = -y
    c, x, _ = m
    fifth = (c * THIRD - x * y, x * THIRD + c * y, z)
    value = dot(fourth, fifth) - THIRD
    return (-value if i == 0 else value), steps + [fifth]


def solve(i, m, middle):
    lo, hi = bracket(i, middle)
    assert extend(i, m, iv(lo))[0].hi < 0 < extend(i, m, iv(hi))[0].lo, (i, middle)
    # An interior enclosure also proves continuity of the displayed formula.
    return extend(i, m, Interval(iv(lo).lo, iv(hi).hi))[1]


def particles(steps, m):
    """One positive arm. A hydrogen inherits its parent's index and sign."""
    p = scale(iv("0.67"), E)
    atoms = [(0, 0, p), (0, 1, add(p, scale(iv("1.08"), sub(E, steps[0]))))]
    for j, (d, e) in enumerate(zip(steps, [*steps[1:], m], strict=True), 1):
        p = add(p, scale(L, d))
        if j == 5:
            assert p[2].lo <= 0 <= p[2].hi
            p = (*p[:2], ZERO)
        atoms.append((j, 0, p))
        mean, diff = scale(HALF, sub(d, e)), scale(COSCALE, cross(d, e))
        for direction in (add(mean, diff), sub(mean, diff)):
            atoms.append((j, 1, add(p, scale(iv("1.09"), direction))))
    return atoms, p


def rotate(p, c, s):
    x, y, z = p
    return c * x - s * y, s * x + c * y, z


def left(p):
    return -p[0], p[1], p[2]


def gap(a, b):
    return max(0, a.lo - b.hi, b.lo - a.hi)


def lower(p, q, independent):
    """Integer lower bound on squared distance, in units of SCALE^-2."""
    dx = gap(p[0], q[0])
    dy = gap(p[1], q[1])
    dz = gap(p[2], q[2])
    if independent:
        dz = min(dz, gap(p[2], -q[2]))
    return dx * dx + dy * dy + dz * dz


def sector(m, steps):
    (a, end_a), (b, end_b) = [particles(d, m) for d in steps]
    u, v, _ = m
    c, s = u * u - v * v, (u + u) * v
    delta = sub(add(end_a, scale(L, m)), rotate(left(end_b), c, s))
    here = [(5 - j, h, left(p)) for j, h, p in b] + [(6 + j, h, p) for j, h, p in a]
    there = [(j + 12, h, add(delta, rotate(p, c, s))) for j, h, p in here]
    return here, there, delta


def certify(i, subdivisions):
    start = Fraction(435 * i, 1000 * subdivisions)
    stop = Fraction(435 * (i + 1), 1000 * subdivisions)
    x = Interval(iv(start).lo, iv(stop).hi)
    m = ((ONE - x * x).sqrt(), x, ZERO)
    steps = [solve(j, m, (start + stop) / 2) for j in range(2)]
    here, there, delta = sector(m, steps)
    minima = [100 * SCALE**2] * 3
    for pairs in (combinations(here, 2), product(here, there)):
        for (j, h, p), (k, g, q) in pairs:
            if abs(j - k) + h + g >= 4:
                minima[h + g] = min(minima[h + g], lower(p, q, j // 6 != k // 6))
    return [*minima, lower(delta, (ZERO,) * 3, False)]


def main():
    # pi < 22/7 and the alternating bound on sin. cos(pi/7) > 0.90.
    t = Fraction(22, 49)
    assert t - t**3 / 6 + t**5 / 120 < Fraction(435, 1000)
    assert 1 - t**2 / 2 + t**4 / 24 - t**6 / 720 > Fraction(9, 10)
    subdivisions = 2175
    minima = list(
        map(
            min,
            zip(*(certify(i, subdivisions) for i in range(subdivisions)), strict=True),
        )
    )
    print("n >= 7, all independent signs,", subdivisions, "parameter intervals.")
    for label, sq, threshold in zip(
        ("C-C", "C-H", "H-H", "step"), minima, (340, 240, 200, 1220), strict=True
    ):
        print(
            label, "lower bound in 0.0001 angstrom units:", isqrt(sq * 10**8) // SCALE
        )
        assert sq * 100**2 > (threshold * SCALE) ** 2
    # Nonadjacent alkene midpoints are at least 2*12.2*cos(pi/n) apart.
    assert 2 * 1220 * 90 // 100 - 2 * (67 + 5 * 150 + 109) > 340


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
