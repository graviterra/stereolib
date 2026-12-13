"""Produce a rounded projection from an exact-cover or stereo table problem.

Uses python-flint balls for an independent high-precision construction.
The output contains the registered xy carbons, scale and error only. Run
check_metric_arm_bounds.py for the underlying uniform contact certificate.
"""

import json
import sys
from fractions import Fraction
from itertools import accumulate
from pathlib import Path

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_independent_polyene_arms import (
    ARMS,
    add,
    bracket,
    cross,
    left,
    rotate,
    scale,
    sub,
)
from check_short_polyene_arms import TEMPLATES
from polyene_closure import arguments


def ball(t):
    return arb(t.numerator) / t.denominator


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def template(n, side, m, bits):
    """Refine a root inside the coarse interval already checked for contacts."""
    c = arb(1) / 3
    s = (1 - c * c).sqrt()
    if n <= 6:
        p, q, r, sign = TEMPLATES[n][side]
        tangents = [arb(i) / 10000 for i in (p, q)]
        lo, hi = (Fraction(r + i, 10000) for i in (-50, 50))
    else:
        *t, _ = ARMS[side]
        tangents = [arb(a) for a in t]
        sign = 2 * side - 1
        cell = int((m[1] * 5000).floor().unique_fmpz())
        assert 0 <= cell < 2175
        lo, hi = bracket(side, Fraction(2 * cell + 1, 10000))

    def forward(u, v, t):
        w = scale(1 / (1 + t * t), add(scale(1 - t * t, v), scale(2 * t, cross(u, v))))
        return add(scale(c, u), scale(s, w)), sub(scale(s, u), scale(c, w))

    half, cosine = arb(1) / 2, arb(3).sqrt() / 2
    start = [(half, arb(0), cosine)]
    b = (cosine, arb(0), -half)
    for t in tangents:
        d, b = forward(start[-1], b, t)
        start.append(d)

    def last(t):
        d, _ = forward(start[-1], b, t)
        z = -d[2] - sum(x[2] for x in start)
        y = sign * (s * s - z * z).sqrt()
        e = (c * m[0] - y * m[1], c * m[1] + y * m[0], z)
        return dot(d, e) - c, [*start, d, e]

    def positive(t):
        h, _ = last(ball(t))
        assert h > 0 or h < 0
        return h > 0

    initial = positive(lo)
    assert positive(hi) != initial
    # For small rings the first 64 steps exactly reproduce the old bracket.
    for _ in range(bits):
        middle = (lo + hi) / 2
        if positive(middle) == initial:
            lo = middle
        else:
            hi = middle
    assert positive(lo) != positive(hi)
    residual, steps = last(ball(lo).union(ball(hi)))
    assert residual.is_finite() and residual.contains(0)
    return steps


def system(old, m, rise, t):
    d = list(old)
    factors = [2 / (1 + u * u) for u in t]
    for i, (u, v) in enumerate(zip(t, factors, strict=True)):
        for j in range(i + 1, 5):
            w = cross(d[i], d[j])
            d[j] = add(d[j], scale(u * v, add(w, scale(u, cross(d[i], w)))))
    f = (arb(0), arb(0), -rise * 2 / 3)
    for a, b in zip(d, old, strict=True):
        f = add(f, sub(a, b))
    columns = []
    tail = (arb(0),) * 3
    for k in range(3, -1, -1):
        tail = add(tail, d[k + 1])
        axis = scale(factors[k], d[k])
        columns.append([*cross(axis, tail), dot(cross(axis, d[-1]), m)])
    value = arb_mat([[v] for v in (*f, dot(d[-1], m) - arb(1) / 3)])
    return value, arb_mat(columns[::-1]).transpose(), d


def displace(old, m, rise, bits):
    """Certify a solution of the four arm equations within the tiny box."""
    t = [arb(0)] * 4
    radius = arb(1) / 2 ** (bits - 50)
    for _ in range(bits.bit_length() + 1):
        f, jac, _ = system(old, m, rise, t)
        inv = jac.mid().inv()
        step = list(inv * f)
        if all(abs(v) < radius / 2 for v in step):
            break
        t = [(u - v).mid() for u, v in zip(t, step, strict=True)]
    else:
        raise ArithmeticError("Newton iteration did not reach the target precision")
    box = [u + arb(0, radius) for u in t]
    assert all(abs(a) < arb("4e-9") for a in box)
    _, jbox, d = system(old, m, rise, box)
    test = inv * jbox
    assert all(
        sum(abs(test[i, j] - int(i == j)) for j in range(4)) < arb(1) / 2
        for i in range(4)
    )
    assert all(abs(v[2]) > arb("1e-5") for v in d)
    base = (arb(67) / 100, arb(0), arb(0))
    return list(accumulate((scale(arb(3) / 2, v) for v in d), add, initial=base))


def render(pairs):
    if not __debug__:
        raise RuntimeError("certified drawing requires assertions")
    n = len(pairs)
    largest = max(1, max(abs(v) for p in pairs for v in p))
    unit = 10**13 * largest
    grid = 10**30 * (n * largest) ** 2
    bits = grid.bit_length() + 100
    with ctx.workprec(bits + 100):
        theta = arb.pi() / n
        m = (theta.cos(), theta.sin(), arb(0))
        old = [template(n, j, m, bits) for j in (0, 1)]
        s, c = (2 * theta).sin(), (2 * theta).cos()

        def end(arm):
            v = tuple(arb(3) * sum(x[i] for x in arm) / 2 for i in range(2))
            return v[0] + arb(67) / 100, v[1], arb(0)

        delta = sub(
            add(end(old[0]), scale(arb(3) / 2, m)), rotate(left(end(old[1])), c, s)
        )

        def rounded(x):
            a = x * grid
            nearest = int((a.mid() + arb(1) / 2).floor().unique_fmpz())
            assert abs(a - nearest) < 1
            return nearest

        cache = {}

        def arm(side, v):
            if (side, v) not in cache:
                cache[side, v] = displace(old[side], m, arb(v) / unit, bits)
            return cache[side, v]

        pts = []
        for i, (a, b) in enumerate(pairs):
            # Sum a geometric series without recursive interval widening.
            angle = 2 * i * theta
            u, v = angle.cos(), angle.sin()
            mean = (1 - u) / 2 + v * m[0] / (2 * m[1])
            imag = (1 - u) * m[0] / (2 * m[1]) - v / 2
            origin = rotate(delta, mean, imag)
            row = [left(w) for w in reversed(arm(1, -b))] + arm(0, a)
            for point in row:
                x, y, _ = add(origin, rotate(point, u, v))
                pts.append([rounded(x), rounded(y)])
    return {"units_per_angstrom": grid, "error": 1, "xy": pts}


if __name__ == "__main__":
    _, pairs = arguments(__doc__)
    print(json.dumps(render(pairs), separators=(",", ":")))
