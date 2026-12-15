"""Exact decimal precision needed to land on the cube's missing-length curve.

On r²+2tr=1, terminating r and t imply that 1/r=r+2t also terminates.
In lowest terms, both numerator and denominator of r have prime factors
only 2 and 5. Since 1/2<r<1, neither is 1. Coprimality leaves only
2^a/5^b and its reciprocal for positive a,b. In either orientation the
numerator of t=(1/r-r)/2 is coprime to 10 and its denominator is
2^(a+1) 5^b. At most 340 decimal places therefore forces a≤339, b≤340.

Run with --show for the exact decimal strings as JSON. The geometric
screen for the containing box is checked by check_ring_cube_bounds.py.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F

R_LO, R_HI, R_SCALE = 24973, 24978, 25000
T_LO, T_HI, T_SCALE = 9, 11, 10000
PLACES = 340


def rectangle() -> None:
    """Certify containment in 0<t≤1/73, |(r+t−1)/t|≤1/5 by monotonicity."""
    a, b = F(R_LO, R_SCALE), F(R_HI, R_SCALE)
    c, d = F(T_LO, T_SCALE), F(T_HI, T_SCALE)
    if (a, b, c, d) != tuple(map(F, ("0.99892", "0.99912", "0.0009", "0.0011"))):
        raise AssertionError("incorrect rectangle")
    if not (F(1, 2) < a < b < 1 and 0 < c < d <= F(1, 73)):
        raise AssertionError("invalid lengths or tilts")
    if ((1 - b) / d, (1 - a) / c) != (F(4, 5), F(6, 5)):
        raise AssertionError("rectangle outside the geometric certificate")


def hits() -> list[tuple[int, int, F, F]]:
    """Enumerate both orientations using integer cross-products throughout."""
    fives = [5**b for b in range(1, PLACES + 1)]
    found = []
    for a in range(1, PLACES):
        p = 1 << a
        for b, q in enumerate(fives, 1):
            for x, y in ((p, q), (q, p)):
                if not R_LO * y <= R_SCALE * x <= R_HI * y:
                    continue
                num, den = y * y - x * x, 2 * x * y
                if T_LO * den <= T_SCALE * num <= T_HI * den:
                    found.append((a, b, F(x, y), F(num, den)))
    return found


def decimal(q: F, places: int) -> str:
    """Render a positive fraction below one, proving its minimum precision."""
    digits, remainder = divmod(q.numerator * 10**places, q.denominator)
    if remainder or digits % 10 == 0:
        raise AssertionError("incorrect decimal precision")
    text = f"0.{digits:0{places}d}"
    if F(text) != q:
        raise AssertionError("inexact decimal serialization")
    return text


def certificate() -> dict:
    rectangle()
    found = hits()
    r = F(2**339, 5**146)
    t = (1 / r - r) / 2
    if found != [(339, 146, r, t)] or t.denominator != 2**340 * 5**146:
        raise AssertionError(("unexpected decimal solutions", found))
    step = F(1, 10**PLACES)
    if r * r + 2 * t * r != 1 or not (
        r * r + 2 * (t - step) * r < 1 < r * r + 2 * (t + step) * r
    ):
        raise AssertionError("incorrect loss curve or neighbor signs")
    return {
        "r": decimal(r, 146),
        "t": decimal(t, 340),
        "r_places": 146,
        "t_places": 340,
        "minimum_common_places": PLACES,
        "matches": len(found),
        "candidates": 2 * (PLACES - 1) * PLACES,
    }


def main() -> None:
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument(
        "--show", action="store_true", help="emit the full decimal witness as JSON"
    )
    args = cli.parse_args()
    result = certificate()
    if args.show:
        print(json.dumps(result))
    else:
        print(
            f"Exactly one hit among {result['candidates']:,} candidates. The minimum is 340 decimal places (146 for r, 340 for t)."
        )


if __name__ == "__main__":
    main()
