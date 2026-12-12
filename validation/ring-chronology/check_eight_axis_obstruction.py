"""Certify the rational estimates in the 3D eight-axis obstruction.

See the tetrahedral tethers note (docs/research-notes/tetrahedral-tethers-note.pdf) for the geometric and Fourier arguments.
The checker encloses all regular links by bend angle. It also covers both
signs assigned to zero swings. No numerical optimizer or floating-point
trigonometry is used. Angles in the proof are in radians.
"""

from fractions import Fraction as F
from itertools import combinations_with_replacement
from math import isqrt

SCALE = 10**12
STEP = 1000  # microradians


def sqrt_down(x):
    return isqrt((x.numerator * SCALE**2) // x.denominator)


def sqrt_up(x):
    return sqrt_down(x) + 1


def cosine(angle, upper):
    """One-sided cosine bound, input in microradians, output scaled by 10^12."""
    assert 0 <= angle <= 1_700_000
    # Orders 12 and 14 bracket cosine by the alternating-series test
    # on the tail. Each term is rounded down by integer division. The
    # ratios after the first are below 1/4. At most seven roundings
    # contribute less than 7/(1-1/4) < 10 scaled units altogether.
    term = total = SCALE
    for k in range(1, 7 if upper else 8):
        term = term * angle**2 // ((2 * k) * (2 * k - 1) * SCALE)
        total += term if k % 2 == 0 else -term
    return total + (10 if upper else -10)


def radius(g, rounding):
    z = F(3, 4) * g
    return z + F(rounding(z * z + F(15, 4)), SCALE)


def swing_cosine(r, g):
    return 1 - (F(9, 4) - (F(15, 4) / r) ** 2) / (2 * (F(9, 4) - F(9, 16) * g * g))


def regular_links():
    # alpha = arccos(g), 2/3 <= g <= 1. r increases with g, c decreases.
    assert cosine(842000, True) * 3 < 2 * SCALE
    for start in range(0, 842000, STEP):
        end = start + STEP
        g_lo = max(F(2, 3), F(cosine(end, False), SCALE))
        g_hi = min(F(1), F(cosine(start, True), SCALE))
        if g_hi < F(2, 3):
            break
        r_lo = max(F(5, 2), radius(g_lo, sqrt_down))
        r_hi = radius(g_hi, sqrt_up)
        low = swing_cosine(r_hi, g_hi)
        high = swing_cosine(r_lo, g_lo)
        assert 0 < low <= high <= 1
        s_lo = F(sqrt_down(1 - high * high), SCALE)
        s_hi = F(sqrt_up(1 - low * low), SCALE)
        assert 0 <= s_lo <= s_hi < F(52, 100)
        # theta + .225 alpha < .575. Round the permitted angle down.
        assert low * SCALE > cosine(575000 - end * 225 // 1000 - 1, True)
        # The square in the vector-area estimate is the sum of the
        # parallel and perpendicular contributions relative to e.
        q_max = 2 * (1 - low)
        budget = F(426, 1000) - F(1445, 1000) * q_max
        parallel = max(
            abs(s_lo - (r_hi + F(134, 100) * g_hi) / 8),
            abs(s_hi - (r_lo + F(134, 100) * g_lo) / 8),
        )
        assert budget > 0
        assert parallel**2 + F(67, 800) ** 2 * (1 - g_lo**2) * q_max < budget**2
        yield end, int(low * SCALE), int(s_lo * SCALE), int(s_hi * SCALE)


def check_shortcuts():
    links = list(regular_links())
    assert len(links) == 842
    cache = {}
    pairs = 0
    for (x, c, s_lo, s_hi), (y, d, t_lo, t_hi) in combinations_with_replacement(
        links, 2
    ):
        bend = x + y
        if bend not in cache:
            cache[bend] = (
                cosine(bend, False),
                cosine(767000 - bend * 225 // 1000 - 1, True),
            )
        relative, target = cache[bend]
        # Opposite signs use c_i c_j + |s_i s_j| cos(alpha_i+alpha_j).
        sine_product = s_lo * t_lo if relative >= 0 else s_hi * t_hi
        assert c * d * SCALE + relative * sine_product > target * SCALE**2
        pairs += 1
    # A zero swing leaves the other arc unchanged and costs at most
    # .225 * .842 in addition to that single-link bound.
    assert 575000 + 225 * 842 < 767000
    assert 4 * 575000 + 2 * 767000 < 1225 * 3141
    return len(links), pairs


def spectral_bounds():
    # cos(pi/8) and sin(pi/8), from their half-angle expressions.
    r_lo, r_hi = F(1414213, 10**6), F(1414214, 10**6)
    assert r_lo**2 < 2 < r_hi**2
    cl, ch = F(92387, 10**5), F(92388, 10**5)
    sl, sh = F(38268, 10**5), F(38269, 10**5)
    assert 4 * cl**2 < 2 + r_lo < 2 + r_hi < 4 * ch**2
    assert 4 * sl**2 < 2 - r_hi < 2 - r_lo < 4 * sh**2
    assert 2 * (1 - ch) > F(1522, 10**4)
    assert 2 * (cl - sh) > F(1082, 10**3)
    z = F(3901, 10000)
    assert (z + F(3, 2)) ** 2 > F(9, 16) * 4 * ch**2 * (F(9, 4) - z)
    assert z < F(27, 16) * (F(1522, 10**4) + F(1082, 10**3) * F(271, 1000) ** 2)


def check_area():
    spectral_bounds()
    boxes = 0
    for k in range(0, 271, 2):
        beta_lo = F(k, 1000)
        beta_hi = beta_lo + F(2, 1000)
        y_lo, y_hi = 1 - beta_hi**2, 1 - beta_lo**2
        for j in range(0, 1000, 2):
            gap_lo = F(j, 1000)
            gap_hi = gap_lo + F(2, 1000)
            if gap_lo > 2 * beta_hi * (1 + beta_hi):
                break
            # gap = 2AB, y = A²+B², area_factor = A²−B².
            area_lo = F(sqrt_down(y_lo * y_lo - gap_hi * gap_hi), SCALE)
            area_hi = F(sqrt_up(y_hi * y_hi - gap_lo * gap_lo), SCALE)
            a_hi = F(sqrt_up((y_hi + area_hi) / 2), SCALE)
            b_hi = F(sqrt_up((y_hi - area_lo) / 2), SCALE)
            third = max(F(0), (gap_lo / 2 - beta_hi * b_hi - beta_hi**2) / a_hi)
            lower = (
                F(3826, 10000) * area_lo
                + 2 * F(923, 1000) * third**2
                - F(924, 1000) * beta_hi**2
            )
            upper = F(556, 1000) - F(1445, 1000) * (
                F(1522, 10000) + F(1082, 1000) * beta_lo**2
            )
            assert lower > upper
            boxes += 1
    return boxes


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    links, pairs = check_shortcuts()
    boxes = check_area()
    print(
        f"Eight axes: {links} bend intervals, {pairs} shortcut pairs, "
        f"{boxes} harmonic boxes. Both sign-pattern cases excluded."
    )
