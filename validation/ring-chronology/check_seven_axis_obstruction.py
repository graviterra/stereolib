"""Verify all rational inequalities in the three-dimensional seven-axis obstruction.

The Fourier projections and rank argument are given in the tetrahedral tethers note (docs/research-notes/tetrahedral-tethers-note.pdf).
This checker bounds their two spectral constants and separates the incompatible
upper and lower estimates on the RMS dot product using rational arithmetic.
"""

from fractions import Fraction as F


def spectral_bounds():
    # t = cos(pi/7) is the root above sqrt(3)/2 of this increasing cubic.
    def cubic(t):
        return 8 * t**3 - 4 * t**2 - 4 * t + 1

    lo, hi = F(900968, 10**6), F(900969, 10**6)
    assert lo**2 > F(3, 4) and cubic(lo) < 0 < cubic(hi)
    b = F(27, 8) * (1 - hi)
    gap_v = F(27, 8) * (4 * lo - 4 * hi**3)
    gap_u_min = 4 * lo**2 - 4 * (2 * hi**2 - 1) ** 2
    gap_u_max = 4 * hi**2 - 4 * (2 * lo**2 - 1) ** 2
    assert gap_u_max >= gap_u_min > 0 and gap_v > 0
    a2 = F(9, 16)
    headroom = F(9, 4) - b
    numerator = b + F(3, 2)
    f = numerator**2 / (a2 * headroom)
    slope = 2 * numerator / (a2 * headroom) + f / headroom
    assert 0 < (4 * hi**2 - f) / gap_u_min < F(74, 1000)
    assert slope * gap_v / gap_u_max > F(68, 10)


def check_bands():
    # Entries are in thousandths. Columns give a range of beta, an upper
    # bound on alpha, a lower bound on RMS(U dot V), and an upper bound on it.
    bands = [
        (0, 30, 273, 232, 229),
        (30, 43, 261, 249, 236),
        (43, 60, 248, 263, 246),
        (60, 80, 223, 288, 251),
        (80, 105, 175, 324, 242),
    ]

    def minimum_eigenvalue(t):
        return (1 - 2 * t - 3 * t * t) / 2

    previous = F(0)
    for row in bands:
        lo, hi, a, lower, upper = (F(item, 1000) for item in row)
        assert lo == previous and hi > lo
        previous = hi
        assert F(74, 1000) - F(68, 10) * lo**2 < a**2
        assert minimum_eigenvalue(a) > 0 and minimum_eigenvalue(hi) > 0
        assert minimum_eigenvalue(a) * minimum_eigenvalue(hi) > lower**2
        assert upper > hi and 2 * (upper - hi) ** 2 > a**2 * (1 + hi) ** 2
        assert lower > upper
    assert F(68, 10) * previous**2 > F(74, 1000)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to verify the rational bounds.")
    spectral_bounds()
    check_bands()
    print(
        "Seven axes: both spectral constants and all five disjoint RMS estimates verified exactly."
    )
