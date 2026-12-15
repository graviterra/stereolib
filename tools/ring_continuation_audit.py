"""Exact finite samples of the five-site ring in UniversalOrbitTensorSummary.

Rows are left slopes u, columns are right slopes v. Each column accepts
precisely the prefixes through its own row under either choice of endpoints
for the squared length window from 1 to 1 + epsilon. The unit triangular
matrix has full rank over every field. The samples avoid the boundary, so
they do not themselves test the different infinite cover numbers.

Run with --size 8 --epsilon 1/100. Use 1e-100 for a very narrow window.
"""

import argparse
import json
from fractions import Fraction
from typing import TypedDict


class Report(TypedDict):
    size: int
    epsilon: str
    u: list[str]
    v: list[str]
    strict_and_closed: list[str]


def residual(k: Fraction, u: Fraction, v: Fraction) -> Fraction:
    """Squared closing distance minus k, times (1 + u²)(1 + v²)."""
    return (8 - k) * u**2 * v**2 + (4 - k) * (u**2 + v**2) - 8 * u * v - k


def probe(u: Fraction, step: Fraction, hi: Fraction) -> Fraction:
    """Bisect toward the unique negative root from inside the band.

    At the root the next prefix strictly exceeds hi. Even the first
    prefix exceeds 1 because changing u to zero shifts the residual by
    less than 20 * epsilon / 32. By continuity both tests hold on an
    interval just inside the root. The last column uses a spare prefix.
    """
    left, right = Fraction(-1), Fraction(0)
    while True:
        v = (left + right) / 2
        if residual(hi, u, v) >= 0:
            left = v
        elif (
            residual(hi, u + step, v) > 0 and residual(Fraction(1), Fraction(0), v) > 0
        ):
            return v
        else:
            right = v


def arm(t: Fraction) -> tuple[Fraction, Fraction]:
    return (1 - t**2) / (1 + t**2), 2 * t / (1 + t**2)


def audit(size: int, epsilon: Fraction) -> Report:
    if not isinstance(epsilon, Fraction):
        raise TypeError("epsilon must be a Fraction")
    if size < 1 or not 0 < epsilon < 1:
        raise ValueError("require size >= 1 and 0 < epsilon < 1")
    hi = 1 + epsilon
    step = epsilon / (32 * size)
    us = [i * step for i in range(size)]
    vs = [probe(u, step, hi) for u in us]
    matrix = []
    for i, u in enumerate(us):
        x, w = arm(u)
        row = []
        for j, v in enumerate(vs):
            y, z = arm(v)
            # T = (1,y,z) and U = (x,1,w) in the fixed O,P,Q frame.
            k = (1 - x) ** 2 + (1 - y) ** 2 + (z - w) ** 2
            if not (-1 < v < 0 and z - w < 0 and 1 < k):
                raise ArithmeticError(f"invalid geometry at {i}, {j}")
            if (1 < k < hi) != (i <= j) or (1 <= k <= hi) != (i <= j):
                raise ArithmeticError(f"unexpected closure at {i}, {j}")
            row.append("1" if k < hi else "0")
        matrix.append("".join(row))
    return {
        "size": size,
        "epsilon": str(epsilon),
        "u": [str(u) for u in us],
        "v": [str(v) for v in vs],
        "strict_and_closed": matrix,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--size", type=int, default=8)
    parser.add_argument("--epsilon", default="1/100")
    args = parser.parse_args()
    try:
        print(json.dumps(audit(args.size, Fraction(args.epsilon)), indent=2))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
