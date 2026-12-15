"""Check decimal optima directly on grids and by exhaustive exponent pairs."""

from __future__ import annotations

import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from ring_cube_precision import SHOW_LIMIT, precision


def optimum(d: int) -> F:
    """Check the exact powers, certificate and decimal eligibility."""
    result = precision(d)
    a, b = result["exponents"]
    p, q = 2**a, 5**b
    if result["reciprocal"] != (p > q):
        raise AssertionError("wrong orientation")
    (x, i), (y, j) = ((2, a), (5, b)) if p < q else ((5, b), (2, a))
    if (
        result["places"] != d
        or result["r"] != f"{x}^{i}/{y}^{j}"
        or result["t"] != f"({y}^{2 * j}-{x}^{2 * i})/(2^{a + 1}*5^{b})"
    ):
        raise AssertionError(("wrong symbolic output", d))
    r = F(min(p, q), max(p, q))
    t = (1 / r - r) / 2
    for x, key in ((r, "r_places"), (t, "t_places")):
        k = result[key]
        if (
            not 1 <= k <= d
            or 10**k % x.denominator
            or 10 ** (k - 1) % x.denominator == 0
        ):
            raise AssertionError(("wrong precision", d, key))
    if d >= 4:
        bounds = result["bracket"]
        a, b = bounds["below"]
        c, e = bounds["above"]
        y, z = F(2**a, 5**b), F(2**c, 5**e)
        if not (
            y < 1 < z
            and a * e - b * c == -1
            and max(a, c) < d <= a + c
            and bounds["minimum_interior_A"] == a + c
            and r == max(y, 1 / z)
        ):
            raise AssertionError(("invalid certificate", d))
    return r


def exhaustive(limit: int) -> None:
    """For every A compare all B≤A using exact integer cross-products."""
    p, q = 1, 2
    fives = [5**b for b in range(limit)]
    for a in range(2, limit):
        u = 2**a
        for b in range(1, a + 1):
            v = fives[b]
            x, y = (u, v) if u < v else (v, u)
            if x * q > p * y:
                p, q = x, y
            if 4 * v > 5 * u:
                break  # all larger B have r<4/5
        if optimum(a + 1) != F(p, q):
            raise AssertionError(("wrong maximum", a + 1))


def main() -> None:
    # For r=x/S, t*S=(S²−x²)/(2x) must be an integer.
    for d in range(1, 6):
        scale = 10**d
        best = max(x for x in range(1, scale) if (scale**2 - x * x) % (2 * x) == 0)
        if optimum(d) != F(best, scale):
            raise AssertionError(("grid mismatch", d))
    exhaustive(1494)
    for d, expected in (
        (339, F(5**59, 2**137)),
        (340, F(2**339, 5**146)),
        (1493, F(2**339, 5**146)),
        (1494, F(5**643, 2**1493)),
    ):
        if optimum(d) != expected:
            raise AssertionError(("wrong jump", d))
    digits = precision(340, show=True)["decimal"]
    r, t = F(digits["r"]), F(digits["t"])
    if r != optimum(340) or r * r + 2 * r * t != 1:
        raise AssertionError("inexact displayed solution")
    for d in (-1, 0, True, 2.5, SHOW_LIMIT + 1):
        try:
            precision(d, show=True)
        except ValueError:
            continue
        raise AssertionError(("bad display request", d))
    print(
        "Exact optima verified at every D from 1 through 1494, including both precision jumps."
    )


if __name__ == "__main__":
    main()
