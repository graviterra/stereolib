"""Exact contact certificate for the two twists at a tetrahedral junction.

Use t = z/(1+z), z >= 0. Polynomial coefficients are in ascending powers
of z, including trailing zeros. The last coefficient gives the test at
t = 1. All distances are in pm. Only the first six levels of each arm
are checked here. The tail estimate uses the separate direction bound.
"""

import json
from fractions import Fraction
from itertools import combinations

RAYS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
FIRST, SECOND = 25, 48
LEVELS = 6
THRESHOLDS = {"CC": 3 * 251**2, "CH": 3 * 216**2, "HH": 106968}


def product(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i + j] += x * y
    return tuple(out)


def add(p, q, factor=1):
    return tuple(x + factor * y for x, y in zip(p, q, strict=True))


def translate(u, v, factor=1):
    return tuple(add(p, q, factor) for p, q in zip(u, v, strict=True))


def dot(u, v):
    products = [product(p, q) for p, q in zip(u, v, strict=True)]
    return tuple(map(sum, zip(*products, strict=True)))


def denominator(d):
    return d**2, 2 * d**2, d**2 + 3


D = product(denominator(FIRST), denominator(SECOND))
D2 = product(D, D)


def scaled(ray, poly=D):
    return tuple(tuple(a * x for x in poly) for a in ray)


def rotate(axis, d, v):
    """Rodrigues numerator for tan(theta/2) = sqrt(3) t/d about axis/sqrt(3)."""
    x, y, z = axis
    cross = ((0, -z, y), (z, 0, -x), (-y, x, 0))
    out = []
    for i in range(3):
        row = (0,) * (len(v[0]) + 2)
        for j in range(3):
            a = d**2 if i == j else 0
            b = 2 * d * cross[i][j]
            c = 2 * axis[i] * axis[j] - (3 if i == j else 0)
            row = add(row, product((a, 2 * a + b, a + b + c), v[j]))
        out.append(row)
    return tuple(out)


def junction(degree):
    """Coordinates times sqrt(3) D. Atom keys are arm, level, H slot (-1 for C)."""
    origin = scaled((0, 0, 0))
    atoms = {(-1, 0, -1): origin}
    directions = []
    for i, u in enumerate(RAYS):
        if i >= degree:
            atoms[-1, 0, i] = translate(origin, scaled(u), 109)
            continue
        j = (i + 1) % 4
        v = tuple(-a for a in RAYS[j])
        sign = (-1) ** (i + 1)
        # The second axis is given in the frame before the first rotation.
        first = [rotate(u, sign * FIRST, scaled(w, denominator(SECOND))) for w in RAYS]
        both = [
            rotate(u, sign * FIRST, rotate(v, sign * SECOND, scaled(w, (1,))))
            for w in RAYS
        ]
        directions.append(translate(both[i], both[j], -1))
        p = translate(origin, scaled(u), 154)
        for n in range(1, LEVELS + 1):
            frame = first if n == 1 else both
            atoms[i, n, -1] = p
            for k in range(4):
                if k not in (i, j):
                    atoms[i, n, k] = translate(p, frame[k], (-1) ** n * 109)
            p = translate(p, frame[j] if n % 2 else frame[i], (-1) ** n * 154)
    return atoms, directions


def pair_kind(a, b):
    i, n, h = a
    j, m, k = b
    if (i, n) == (j, m):
        return None
    if h >= 0 or k >= 0:
        return "HH" if h >= 0 and k >= 0 else "CH"
    if n + m == 1 or (i == j and abs(n - m) == 1):
        return None
    return "CC"


def check_directions(directions):
    # Each scaled vector has norm sqrt(8) D. Test cosine < 1/10.
    norm2 = tuple(8 * x for x in D2)
    if any(dot(w, w) != norm2 for w in directions):
        raise ArithmeticError("arm direction norm")
    smallest = min(
        min(add(norm2, dot(u, v), -10)) for u, v in combinations(directions, 2)
    )
    if smallest <= 0:
        raise ArithmeticError("arm direction bound")
    return smallest


def certificate():
    minima = {kind: {} for kind in THRESHOLDS}
    rows = []
    direction_min = None
    for degree in range(1, 5):
        atoms, directions = junction(degree)
        if degree == 4:
            direction_min = check_directions(directions)
        counts = dict.fromkeys(THRESHOLDS, 0)
        contacts = 0
        for a, b in combinations(atoms, 2):
            kind = pair_kind(a, b)
            if kind is None:
                continue
            delta = translate(atoms[a], atoms[b], -1)
            square = dot(delta, delta)
            gap = add(square, D2, -THRESHOLDS[kind])
            if min(gap[1:]) <= 0 or gap[0] < 0 or (gap[0] == 0 and kind != "HH"):
                raise ArithmeticError((degree, a, b, gap))
            contacts += gap[0] == 0
            counts[kind] += 1
            stats = minima[kind]
            for key, value in (
                ("positive_coefficient", min(x for x in gap if x)),
                ("endpoint_squared_pm2", Fraction(square[-1], 3 * D2[-1])),
            ):
                stats[key] = min(stats.get(key, value), value)
            if kind == "HH":
                # Squared clearance > 35656 + (202² - 35656)t² for 0 < t <= 1.
                extra = product(D2, (0, 0, 3 * 202**2 - THRESHOLDS[kind]))
                stronger = add(product(gap, (1, 2, 1)), extra, -1)
                value = min(stronger[1:])
                if value <= 0:
                    raise ArithmeticError((degree, a, b, stronger))
                key = "quadratic_bound_min_nonconstant_coefficient"
                stats[key] = min(stats.get(key, value), value)
        rows.append({"degree": degree, "pairs": counts, "hh_equal_at_zero": contacts})
    if minima["HH"]["endpoint_squared_pm2"] <= 202**2:
        raise ArithmeticError("endpoint hydrogen clearance")
    return {
        "twist_denominators": [FIRST, SECOND],
        "levels": LEVELS,
        "cases": rows,
        "minima": minima,
        "direction_min_coefficient": direction_min,
    }


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2, default=str))
