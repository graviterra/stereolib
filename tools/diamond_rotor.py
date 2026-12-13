"""Certificate for freely rotating methyl hydrogens on fixed diamond carbons.

A grid angle has tan(theta/2) = sqrt(3) m / 60. Cartesian numerators
are in pm times sqrt(3), with one positive denominator per group.
All comparisons are integral. The continuous extension costs <3 pm
per hydrogen and is proved in the accompanying note.
"""

import argparse
import json
from fractions import Fraction
from itertools import product
from math import sqrt
from pathlib import Path

from diamond_cycle import STEPS

GRID = range(-20, 21)
BOUND = 3 * 174**2


def add(p, v, k):
    return tuple(x + k * y for x, y in zip(p, v, strict=True))


def times(v, k):
    return tuple(k * x for x in v)


def cross(v, w):
    a, b, c = v
    x, y, z = w
    return b * z - c * y, c * x - a * z, a * y - b * x


def group(center, axis, m):
    """Rational Rodrigues matrix applied to each of the three free rays."""
    k = STEPS[axis]
    den = 3600 + 3 * m * m
    coords = []
    for j, v in enumerate(STEPS):
        if j != axis:
            num = add(times(v, 3600 - 3 * m * m), cross(k, v), 120 * m)
            # k dot v = -1 on each free ray.
            num = add(num, k, -2 * m * m)
            coords.append(add(times(center, den), num, 109))
    return den, tuple(coords)


def separation(g, h):
    """Three times the least squared intergroup distance in pm."""
    a, x = g
    b, y = h
    return Fraction(
        min(
            (b * i - a * r) ** 2 + (b * j - a * s) ** 2 + (b * k - a * t) ** 2
            for (i, j, k), (r, s, t) in product(x, y)
        ),
        (a * b) ** 2,
    )


def table(x, y):
    return {(i, j): separation(p, q) for i, p in x.items() for j, q in y.items()}


def report(name, cases, worst):
    d, where = worst
    if d >= BOUND:
        raise ArithmeticError(f"failed grid bound for {name} at {where}")
    return {
        "case": name,
        "grid_tuples": cases,
        "maximum_scaled_square": str(d),
        "attaining_indices": where,
        "maximum_pm": sqrt(d / 3),
    }


def certificate():
    x = times(STEPS[0], -154)
    y = times(STEPS[1], -154)
    a = add(x, STEPS[2], 154)
    r = add(a, STEPS[1], -154)

    def rotor(p, k):
        return {i: group(p, k, i) for i in GRID}

    results = []
    for u, v in ((1, 0), (1, 2), (2, 2), (2, 3)):
        xx = rotor(x, u)
        yy = rotor(y, v)
        xy = table(xx, yy)
        best = max((d, key) for key, d in xy.items())
        if (u, v) != (2, 3):
            results.append(report(f"axes {u}{v}", len(xy), best))
            continue
        loose, angles = best
        for kind, third in (
            ("H", {0: (1, (add(a, STEPS[1], -109),))}),
            ("methyl", rotor(r, 1)),
        ):
            xz = table(xx, third)
            yz = table(yy, third)
            best3 = max(
                (min(xy[i, j], xz[i, k], yz[j, k]), (i, j, k))
                for i, j, k in product(xx, yy, third)
            )
            results.append(report(f"axes 23 with {kind}", len(xy) * len(third), best3))
    if loose <= 106968:
        raise ArithmeticError("expected a counterexample to the two-group shortcut")
    return {
        "units": "scaled squares in 3 pm^2, compare to 3 times a squared distance in pm",
        "grid": results,
        "axes_23_without_neighbor": {
            "maximum_scaled_square": str(loose),
            "attaining_indices": angles,
            "maximum_pm": sqrt(loose / 3),
        },
        "strict_upper_pm": 180,
    }


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, help="write to a new JSON file")
    args = p.parse_args()
    result = json.dumps(certificate(), indent=2)
    if args.output:
        with args.output.open("x", encoding="ascii") as f:
            f.write(result + "\n")
    print(result)


if __name__ == "__main__":
    main()
