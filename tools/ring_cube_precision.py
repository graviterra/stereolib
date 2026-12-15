#!/usr/bin/env python3
"""Largest 0<r<1 on r²+2tr=1 with r and t on the D-place decimal grid.

  python3 -B tools/ring_cube_precision.py 340 --show
  python3 -B tools/ring_cube_precision.py 1494

This is an arithmetic result. The cube geometry requires its own domain
check, especially at small D. The tilt t is positive with no upper bound.

Terminating r and 1/r=r+2t force the reduced numerator and denominator
of r to use only primes 2 and 5. For D≥3 the point 4/5 already works.
Hence a better point must have r=min(x,1/x), x=2^A/5^B with A≥B≥1.
The denominator of t is 2^(A+1) 5^B, so A≤D−1.

Write y=2^a/5^b<1<z=2^c/5^d. Replacing one endpoint by yz preserves
ad−bc=−1. Thus x=y^k z^j for integers k,j. If y<x<z then both are
positive. Opposite signs or a zero put x outside, and two nonpositive
coefficients contradict A>0. Therefore A≥a+c, excluding every interior
competitor once a+c≥D. The next product compares y with 1/z exactly.

Each update increases a+c, so there are fewer than D updates. Each uses
one multiplication of integers with O(D) bits and a bit-length comparison.
Working storage is O(D) bits. Symbolic output needs only O(log D) digits.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F

SHOW_LIMIT = 2000


def _decimal(q: F, places: int) -> str:
    """Long division avoids global decimal conversion settings."""
    whole, rem = divmod(q.numerator, q.denominator)
    digits = []
    for _ in range(places):
        digit, rem = divmod(10 * rem, q.denominator)
        digits.append(str(digit))
    if rem or digits[-1] == "0":
        raise AssertionError("wrong minimum decimal precision")
    return f"{whole}." + "".join(digits)


def precision(places: int, *, show: bool = False) -> dict:
    """Return the optimum and a bracketing certificate, using exponent pairs."""
    if type(places) is not int or places < 1:
        raise ValueError("expected a positive integer number of decimal places")
    if show and places > SHOW_LIMIT:
        raise ValueError(
            f"--show supports D ≤ {SHOW_LIMIT}. Omit it for symbolic output."
        )
    out = {"places": places}
    if places <= 3:
        # r = 1/5, 1/2, 4/5 respectively. Direct grid checks in the replay.
        a, b, invert = [(0, 1, False), (1, 0, True), (2, 1, False)][places - 1]
    else:
        a, b, c, d = 2, 1, 3, 1
        five_b = five_d = 5
        while True:
            product = five_b * five_d
            # A positive power of five never equals a positive power of two.
            invert = product.bit_length() > a + c
            if a + c >= places:
                break
            if invert:
                a, b, five_b = a + c, b + d, product
            else:
                c, d, five_d = a + c, b + d, product
        if a * d - b * c != -1:
            raise AssertionError("lost the unimodular basis")
        out["bracket"] = {"below": [a, b], "above": [c, d], "minimum_interior_A": a + c}
        if invert:
            a, b = c, d
    numerator, denominator = ((5, b), (2, a)) if invert else ((2, a), (5, b))
    p, u = numerator
    q, v = denominator
    out.update(
        {
            "exponents": [a, b],
            "reciprocal": invert,
            "r": f"{p}^{u}/{q}^{v}",
            "t": f"({q}^{2 * v}-{p}^{2 * u})/(2^{a + 1}*5^{b})",
            "r_places": v,
            "t_places": a + 1,
        }
    )
    if show:
        r = F(p**u, q**v)
        out["decimal"] = {"r": _decimal(r, v), "t": _decimal((1 / r - r) / 2, a + 1)}
    return out


def main() -> None:
    cli = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    cli.add_argument("places", type=int, metavar="D")
    cli.add_argument(
        "--show",
        action="store_true",
        help=f"include full decimals up to D={SHOW_LIMIT}",
    )
    args = cli.parse_args()
    try:
        print(json.dumps(precision(args.places, show=args.show)))
    except ValueError as exc:
        cli.error(str(exc))


if __name__ == "__main__":
    main()
