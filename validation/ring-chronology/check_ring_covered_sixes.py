"""Check the six-site binary-cover obstruction in sixth-covered.tex.

Exact calculation over the integers, with one indeterminate d. Coefficients
are in ascending order. Nonzero tests used to prune hold for every characteristic
zero or greater than 37. No finite-field search or five-site classification.
"""

import json
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, isqrt


def poly(*coefficients):
    n = len(coefficients)
    while n and not coefficients[n - 1]:
        n -= 1
    return coefficients[:n]


ZERO = ()
ONE = (1,)
D = (0, 1)


def add(*args):
    return poly(
        *(sum(a[j] for a in args if j < len(a)) for j in range(max(map(len, args))))
    )


def scale(k, f):
    return tuple(k * x for x in f) if k else ZERO


def mul(a, b):
    if not a or not b:
        return ZERO
    v = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            v[i + j] += x * y
    return poly(*v)


@cache
def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return add(
        *(
            mul(
                scale((-1) ** j, row[0]),
                det(tuple(r[1:] for k, r in enumerate(rows) if k != j)),
            )
            for j, row in enumerate(rows)
            if row[0]
        ),
        ZERO,
    )


@cache
def coefficients(five):
    """The signed homogeneous minors, scaled for the affine relation."""
    return tuple(
        mul(scale((-1) ** i, row[-1]), det(five[:i] + five[i + 1 :]))
        for i, row in enumerate(five)
    )


def opposite(values):
    return tuple(add(x, y) for x, y in combinations(values, 2))


def point(x, y, z):
    return (poly(x), poly(y), poly(z), ONE)


ANCHOR = (
    point(1, 1, 0),
    point(1, 0, 0),
    point(0, 1, 0),
    point(0, 0, 1),
    (ZERO, ZERO, D, ONE),
)
FRAMES = tuple(combinations(ANCHOR, 4))
TRIPLES = tuple(combinations(ANCHOR, 3))


def profiles():
    """Homogeneous coordinates (x,y,z,1) cleared of denominators."""
    # Both frame equations pin z, forcing d = -1.
    for t, r in product((-1, 1, 3), (-2, 2)):
        yield ((2,), (t,), (r,), (2,))
    # z = 0, x = 0.
    yield (ZERO, D, ZERO, ONE)
    yield (ZERO, ONE, ZERO, D)
    for x in range(2):
        # u*y + v*z = w, and a*y + b*z/d = c.
        lines = [(0, 1, 1), (1, 1, 0), (1, 1, 1)]
        if x:
            lines += [(0, 1, -1), (1, 2, 0), (1, 2, 1)]
        else:
            lines += [(1, 1, 2), (1, 2, 1), (1, 2, 2)]
        for (u, v, w), (a, b, c) in product(lines, repeat=2):
            den = poly(u * b, -a * v)
            if den:
                yield (scale(x, den), poly(w * b, -v * c), poly(0, u * c - a * w), den)


def nondegenerate(site, zero):
    _, y, _, den = site
    return not (zero(den) or zero(y) or zero(add(y, scale(-1, den))))


@cache
def smooth(n):
    n = abs(n)
    if n == 0:
        return False
    for i in range(2, 38):
        while n % i == 0:
            n //= i
    return n == 1


def primitive(f):
    k = gcd(*f) * (1 if f[-1] > 0 else -1)
    if not smooth(k):
        raise ValueError(("content", f))
    return tuple(x // k for x in f)


def factors(f):
    g = primitive(f)
    if len(g) == 1:
        return set()
    if len(g) == 2:
        return {g}
    c, b, a = g
    disc = b * b - 4 * a * c
    if disc < 0 or isqrt(disc) ** 2 != disc:
        return {g}
    return {primitive(poly(b + t, 2 * a)) for t in (-isqrt(disc), isqrt(disc))}


def markers(site):
    """Force a new zero pair sum in one of the five frame extensions."""
    if not nondegenerate(site, lambda x: not x):
        return set()
    tests = [coefficients(frame + (site,)) for frame in FRAMES]
    if any(v.count(ZERO) >= 2 for v in tests):
        return set()
    for values in tests:
        sums = opposite(values)
        if sums.count(ZERO) < 2:
            return {g for f in sums if f for g in factors(f)}
    raise ValueError(("free site", site))


@cache
def remainder(g, f):
    # Pseudo-division by g. The scale is a power of its leading coefficient.
    if not smooth(g[-1]):
        raise ValueError(("leading coefficient", g))
    while len(f) >= len(g):
        f = add(scale(g[-1], f), (0,) * (len(f) - len(g)) + scale(-f[-1], g))
    return f


def zero(g, f):
    return not remainder(g, f)


@cache
def possible(g, f):
    """False certifies that f is nonzero at every allowed root of g."""
    r = remainder(g, f)
    if len(r) < 2:
        return not smooth(r[0] if r else 0)
    c, b, a = g
    u, v = r
    return not smooth(a * u * u - b * u * v + c * v * v)


def passes(g, values):
    return (
        sum(zero(g, t) for t in values) <= 1
        and sum(possible(g, t) for t in opposite(values)) >= 2
    )


def allowed(g, site):
    return nondegenerate(site, lambda f: zero(g, f)) and all(
        passes(g, coefficients(frame + (site,))) for frame in FRAMES
    )


@cache
def mask(g, frame, site):
    """Seven nonconstant assignments on the frame, fourth bit fixed zero."""
    a, b, c, _, e = coefficients(frame + (site,))
    return sum(
        1 << j
        for j, m in enumerate((a, b, c, add(a, b), add(a, c), add(b, c), add(a, b, c)))
        if possible(g, m) or possible(g, add(m, e))
    )


def compatible(g, x, y):
    return all(mask(g, frame, x) & mask(g, frame, y) for frame in FRAMES) and all(
        passes(g, coefficients(t + (x, y))) for t in TRIPLES
    )


def two():
    """Exclude every compatible two-by-two rectangle of exterior sites."""
    sites = sorted(set(profiles()))
    gates = set().union(*(markers(x) for x in sites)) - {D, (-1, 1), (-2, 1), (-1, 2)}
    counts = []
    for f in sorted(gates):
        # Retest all sites: different markers can share a root modulo p.
        left = [x for x in sites if allowed(f, x)]
        right = [(y, x, z, h) for x, y, z, h in left]
        neighbors = {x: {y for y in right if compatible(f, x, y)} for x in left}
        for x, z in combinations(left, 2):
            if not compatible(f, x, z):
                continue
            for y, w in combinations(neighbors[x] & neighbors[z], 2):
                if compatible(f, y, w):
                    raise ValueError(("rectangle", f, x, z, y, w))
        counts.append((f, len(left), sum(map(len, neighbors.values()))))
    return len(sites), len(gates), [r for r in counts if r[1]]


def three():
    """When every full five has three covers, exterior sites are binary."""
    base = (
        point(0, 0, 0),
        point(1, 0, 0),
        point(0, 1, 0),
        point(0, 0, 1),
        point(1, 1, 1),
    )
    frames = tuple(combinations(base, 4))
    seeds = set()
    # Sum lambda_i a_i = -lambda_X X.
    for frame in frames:
        for row in set(permutations((1, 1, 1, -1, -2))):
            seeds.add(
                tuple(
                    add(*(scale(c, u) for c, u in zip(row, col))) for col in zip(*frame)
                )
            )

    def unit(t):
        if len(t) > 1:
            raise ValueError(("not constant", t))
        return bool(t) and smooth(t[0])

    def trial(site):
        for frame in frames:
            v = coefficients(frame + (site,))
            required = 3 if all(map(unit, v)) else 2
            if v.count(ZERO) > 1 or sum(not unit(f) for f in opposite(v)) < required:
                return False
        return True

    keep = sorted(x for x in seeds if trial(x))
    for x in keep:
        if any(u and u != x[-1] for u in x[:3]):
            raise ValueError(("nonbinary", x))
    return len(seeds), len(keep)


if __name__ == "__main__":
    print(json.dumps({"two": two(), "three": three()}))
