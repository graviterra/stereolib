"""Construct the perturbations used in the finite projection experiments.

Angles, target displacements and atom positions are enclosed on the same
outward 160-bit grid as the reference arms. A rational Newton step locates
a box, and the interval Jacobian certifies a root inside it.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import accumulate
from math import isqrt

from check_independent_polyene_arms import (
    COSCALE,
    HALF,
    ONE,
    SCALE,
    ZERO,
    E,
    Interval,
    L,
    add,
    cross,
    dot,
    iv,
    left,
    rotate,
    scale,
    sector,
    sub,
)
from check_short_polyene_arms import TEMPLATES, arm, heading

UNIT = 10000
GRID = 10**12


def invert(rows):
    matrix = [
        [F(x.lo + x.hi, 2 * SCALE) for x in row] + [F(i == j) for j in range(4)]
        for i, row in enumerate(rows)
    ]
    for i in range(4):
        k = next(j for j in range(i, 4) if matrix[j][i])
        matrix[i], matrix[k] = matrix[k], matrix[i]
        row = matrix[i]
        matrix[i] = [x / row[i] for x in row]
        for j in range(4):
            if i != j:
                matrix[j] = [
                    x - y * matrix[j][i]
                    for x, y in zip(matrix[j], matrix[i], strict=True)
                ]
    return [[iv(x) for x in row[4:]] for row in matrix]


def equations(old, m, rise, t):
    # Successive rotations about the current bond directions. The derivative
    # with respect to an angle rotates the final downstream steps together.
    steps = list(old)
    factors = [(ONE + ONE) * (ONE + a * a).reciprocal() for a in t]
    for i, (u, w) in enumerate(zip(t, factors, strict=True)):
        axis = steps[i]
        for j in range(i + 1, 5):
            v = cross(axis, steps[j])
            steps[j] = add(steps[j], scale(u * w, add(v, scale(u, cross(axis, v)))))
    residual = (ZERO, ZERO, -iv(F(2 * rise, 3 * UNIT)))
    for d, e in zip(steps, old, strict=True):
        residual = add(residual, sub(d, e))
    tail = (ZERO,) * 3
    cols = []
    for k in range(3, -1, -1):
        tail = add(tail, steps[k + 1])
        v = scale(factors[k], steps[k])
        cols.append((*cross(v, tail), dot(cross(v, steps[-1]), m)))
    return (
        (*residual, dot(steps[-1], m) - iv(F(1, 3))),
        list(zip(*cols[::-1], strict=True)),
        steps,
    )


def midpoint(x):
    return iv(F(x.lo + x.hi, 2 * SCALE))


def enclose(old, m, rise):
    centre = [ZERO] * 4
    for _ in range(5):
        f, jac, _ = equations(old, m, rise, centre)
        inverse = invert(jac)
        centre = [
            midpoint(z - dot(row, f)) for z, row in zip(centre, inverse, strict=True)
        ]
    height = F(1, 10**16)
    radius = iv(height).hi
    f, jac, _ = equations(old, m, rise, centre)
    inverse = invert(jac)
    _, matrix, new = equations(
        old, m, rise, [Interval(v.lo - radius, v.hi + radius) for v in centre]
    )
    correction = max(dot(row, f).magnitude() for row in inverse)
    lipschitz = max(
        sum(
            ((ONE if i == j else ZERO) - dot(row, col)).magnitude()
            for j, col in enumerate(zip(*matrix, strict=True))
        )
        for i, row in enumerate(inverse)
    )
    assert correction * 2 < height and 2 * lipschitz < 1
    return new, correction / height + lipschitz


def particles(d, m):
    base = scale(iv("0.67"), E)
    carbons = list(accumulate((scale(L, v) for v in d), add, initial=base))
    hydrogens = [add(base, scale(iv("1.08"), sub(E, d[0])))]
    for p, u, v in zip(carbons[1:], d, [*d[1:], m], strict=True):
        mean, diff = scale(HALF, sub(u, v)), scale(COSCALE, cross(u, v))
        hydrogens.extend(
            add(p, scale(iv("1.09"), q)) for q in (add(mean, diff), sub(mean, diff))
        )
    return carbons + hydrogens


@lru_cache(None)
def reference(n):
    m = heading(n)
    steps = [arm(m, q) for q in TEMPLATES[n]]
    _, _, delta = sector(m, steps)
    return m, steps, delta


@lru_cache(None)
def certified(n, side, rise):
    m, steps, _ = reference(n)
    if not __debug__:
        raise RuntimeError("geometry proof requires assertions")
    assert n in (3, 4, 6) and abs(rise) <= 8
    d, ratio = enclose(steps[side], m, rise)
    pts = particles(d, m)
    moved = max(
        sum(v.magnitude() ** 2 for v in sub(p, q))
        for p, q in zip(pts, particles(steps[side], m), strict=True)
    )
    slope = min(max(v[2].lo, -v[2].hi) for v in d)
    assert moved < F(15, 1000) ** 2 and slope > 0
    return pts[:6], (
        int(10**9 * ratio) + 1,
        isqrt(int(10**12 * moved)) + 1,
        10**9 * slope // SCALE,
    )


def build_rows(coefficients):
    """Each row (a,b) contributes a*right+b*left to the cyclic depth sum."""
    n = len(coefficients)
    m, _, step = reference(n)
    u, v, _ = m
    c, s = u * u - v * v, (u + u) * v
    origin = (ZERO,) * 3
    co, si = ONE, ZERO
    rows = []
    for a, b in coefficients:
        right = certified(n, 0, a)[0]
        rev = certified(n, 1, -b)[0]
        row = [left(w) for w in reversed(rev)] + right
        rows.append([add(origin, rotate(q, co, si)) for q in row])
        origin = add(origin, rotate(step, co, si))
        co, si = co * c - si * s, si * c + co * s
    assert all(w.lo <= 0 <= w.hi for w in origin)
    return rows


def rounded(x):
    z = (GRID * (x.lo + x.hi) + SCALE) // (2 * SCALE)
    assert (z - 1) * SCALE <= GRID * x.lo and GRID * x.hi <= (z + 1) * SCALE
    return z


def drawing(rows):
    return {
        "units_per_angstrom": GRID,
        "error": 1,
        "xy": [[rounded(x), rounded(y)] for row in rows for x, y, _ in row],
    }


def spatial(rows, coefficients, signs):
    """Emit one compatible 3D realization in fixed registration, in angstroms."""
    result = []
    z = 0
    for row, (a, b), (r, l) in zip(rows, coefficients, signs, strict=True):
        z += b * l
        for i, (x, y, h) in enumerate(row):
            depth = iv(F(z, UNIT)) + iv(l if i < 6 else r) * h
            result.append([rounded(v) / GRID for v in (x, y, depth)])
        z += a * r
    assert z == 0
    return result
