"""Uniform inverse-function certificate with outward integer intervals on 2^-160.

Includes the projected carbon test, reference contacts, torsion Jacobian,
and narrow exceptions to the initial slope brackets. Run with assertions.
"""

import json
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

from check_independent_polyene_arms import (
    ONE,
    SCALE,
    ZERO,
    Interval,
    add,
    bracket,
    cross,
    dot,
    extend,
    gap,
    iv,
    lower,
    rotate,
    sector,
    solve,
)
from check_short_polyene_arms import TEMPLATES, arm, heading


def det3(row):
    return dot(row[0], cross(row[1], row[2]))


def evidence(d, m):
    tail = (ZERO,) * 3
    rows = []
    for i in range(4, 0, -1):
        tail = add(tail, d[i])
        v = d[i - 1]
        rows.append((*cross(v, tail), dot(cross(v, d[-1]), m)))
    det = ZERO
    for a, block in enumerate(rows):
        minor = det3([row[:3] for b, row in enumerate(rows) if b != a])
        det = det + (block[-1] if a % 2 else -block[-1]) * minor
    return max(det.lo, -det.hi), min(max(v[2].lo, -v[2].hi) for v in d)


def checks(m, steps, n=None):
    here, there, delta = sector(m, steps)
    if n is None:
        groups = (combinations(here, 2), product(here, there))
    else:
        atoms = here + there
        u, v, _ = m
        c, s = u * u - v * v, (u + u) * v
        for _ in range(2, n):
            there = [(j + 12, h, add(delta, rotate(p, c, s))) for j, h, p in there]
            atoms.extend(there)
        assert len(atoms) == 34 * n
        groups = (combinations(atoms, 2),)
    contacts = [100 * SCALE**2] * 4
    for pairs in groups:
        for (j, h, p), (k, g, q) in pairs:
            dist = abs(k - j)
            if n is not None:
                dist = min(dist, 12 * n - dist)
            if h == g == 0 and dist >= 2:
                planar = gap(p[0], q[0]) ** 2 + gap(p[1], q[1]) ** 2
                contacts[3] = min(contacts[3], planar)
            if dist + h + g >= 4:
                contacts[h + g] = min(contacts[h + g], lower(p, q, j // 6 != k // 6))
    if n is None:
        contacts.append(lower(delta, (ZERO,) * 3, False))
    return contacts


def sin_bounds(n):
    """3.1415926 < pi < 3.1415927, n >= 7."""
    a, b = F("3.1415926") / n, F("3.1415927") / n
    return a - a**3 / 6 + a**5 / 120 - a**7 / 5040, b - b**3 / 6 + b**5 / 120


def refine(n, side):
    lo, hi = sin_bounds(n)
    x = Interval(iv(lo).lo, iv(hi).hi)
    m = ((ONE - x * x).sqrt(), x, ZERO)
    t0, t1 = bracket(side, (lo + hi) / 2)
    assert extend(side, m, iv(t0))[0].hi < 0 < extend(side, m, iv(t1))[0].lo
    for _ in range(25):
        mid = (t0 + t1) / 2
        test = extend(side, m, iv(mid))[0]
        if test.hi < 0:
            t0 = mid
        elif test.lo > 0:
            t1 = mid
        else:
            break
    # The contacts were certified on the original grid bracket. The
    # refined root must be in that same box, including its x interval.
    i = int(5000 * lo)
    assert 5000 * hi < i + 1
    a, b = bracket(side, F(2 * i + 1, 10000))
    assert a <= t0 < t1 <= b
    steps = extend(side, m, Interval(iv(t0).lo, iv(t1).hi))[1]
    return evidence(steps, m)


def summarize(bounds, contacts):
    det, slope = (min(column) for column in zip(*bounds, strict=True))
    values = [10000 * isqrt(min(col)) // SCALE for col in zip(*contacts, strict=True)]
    assert det * 20 > SCALE and slope * 100000 > SCALE
    assert all(a > b for a, b in zip(values, (34010, 24010, 20010, 15010, 122000)))
    return {
        "det_micro": 10**6 * det // SCALE,
        "slope_nano": 10**9 * slope // SCALE,
        "distance_1e4_A": values,
    }


def main():
    if not __debug__:
        raise RuntimeError("interval certificates require assertions")
    result = {}
    for n in range(2, 7):
        m = heading(n)
        d = [arm(m, q) for q in TEMPLATES[n]]
        result[n] = summarize([evidence(v, m) for v in d], [checks(m, d, n)])
    assert sin_bounds(7)[1] < F(435, 1000)
    assert 1 - F(22, 49) ** 2 / 2 + F(22, 49) ** 4 / 24 - F(22, 49) ** 6 / 720 > F(
        9, 10
    )
    allbounds = []
    contacts = []
    misses = [set(), set()]
    for i in range(2175):
        lo, hi = F(i, 5000), F(i + 1, 5000)
        x = Interval(iv(lo).lo, iv(hi).hi)
        m = ((ONE - x * x).sqrt(), x, ZERO)
        d = [solve(j, m, (lo + hi) / 2) for j in range(2)]
        contacts.append(checks(m, d))
        for j, q in enumerate(d):
            det, slope = evidence(q, m)
            if slope * 100000 <= SCALE:
                misses[j].add(i)
                continue
            allbounds.append((det, slope))
    # Monotonicity plus the sine enclosures isolate every relevant integer n.
    exc = []
    for j, missing in enumerate(misses):
        low, high = F(min(missing), 5000), F(max(missing) + 1, 5000)
        assert sin_bounds(200)[1] < low
        ns = [
            n
            for n in range(7, 200)
            if sin_bounds(n)[0] <= high and sin_bounds(n)[1] >= low
        ]
        for n in ns:
            allbounds.append(refine(n, j))
        exc.append({"intervals": [min(missing), max(missing)], "sizes": ns})
    result["large"] = summarize(allbounds, contacts)
    result["refinements"] = exc
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
