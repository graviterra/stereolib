"""Exclude non-width-one type B quintuples in a ten passing five, p > 419.

Uses the stable and small-rational exclusions (run those separate checkers
as well). Here t is a formal parameter, specialized in the prime field.
Integer masks denote possible prime divisors, with 0 for all and 1 for none.
No factorization of a large integer or finite-field root finding is needed.
"""

import json
from collections import Counter, defaultdict
from functools import cache
from itertools import chain, combinations, product
from math import gcd, lcm, prod

from check_ring_rational_quintuples import RATIOS, chart, mixed
from check_ring_stable_quintuples import (
    DOUBLES,
    INDICES,
    LIMIT,
    PAIRS,
    b_lines,
    large,
    omit,
    require,
)
from sympy import ZZ
from sympy.polys.rings import ring

K, T = ring("t", ZZ)
A = (K(1), K(-2), T, -2 * T, 1 + T)
# M_12 in the chart y_0=0. The second vector has coordinate sum zero.
MID = tuple(tuple(map(K, r)) for r in ((0, 1, 0, 1, -1), (0, 0, 1, -2, 1)))


def choices(z, only_a=False):
    for i, j in PAIRS:
        yield (z[i] + z[j],)
    if not only_a:
        for i, j, k, l in DOUBLES:
            yield z[i] + 2 * z[j], z[k] + 2 * z[l]


def base(y):
    return 2 * y[0] + y[1], 2 * y[2] + y[3], sum(y)


def on_mid(y):
    u, v, s = base(y)
    return u == s and v == s


def in_triangle(y):
    u, v, s = base(y)
    return any(u == i * s and v == j * s for i in range(3) for j in range(3 - i))


@cache
def factors(x):
    require(bool(x), "zero has no finite list of factors")
    c, terms = x.factor_list()
    require(large(int(c)) == 1 and c * prod(f**n for f, n in terms) == x, x)
    return tuple(f for f, _ in terms)


def small(f):
    if f.degree() != 1:
        return False
    # Normalize the fraction so |numerator| > denominator for RATIOS.
    # ±2, ±1 and zero are excluded by the anchor hypothesis.
    u, v = -int(f.get((0,), 0)), int(f[(1,)])
    if max(abs(u), abs(v)) <= 2:
        return any(
            (v * x).evaluate(0, 0) + u * x.get((1,), 0) == 0
            for x in (*A, *(A[i] + A[j] for i, j in PAIRS))
        )
    if abs(u) < abs(v):
        u, v = v, u
    return (u, v) in RATIOS or (-u, -v) in RATIOS


@cache
def mask(f, x):
    """A common root modulo p forces divisibility of the resultant."""
    if not x:
        return 0
    m = large(int(f.resultant(x)))
    if not m:
        # Where a zero resultant is used to exclude a site, we need
        # vanishing at EVERY root. Verify exact divisibility in Z[t].
        require(x.exquo(f) * f == x, (x, f))
    return m


@cache
def safe(u, v):
    # A selected row must not vanish identically in its line coordinates
    # even after specialization. Consider every factor of its first
    # nonzero entry, then test the other entry by resultant.
    if not u:
        return bool(v) and all(small(f) for f in factors(v))
    return all(small(f) or mask(f, v) == 1 for f in factors(u))


def cut(z, w, predicate, only_a=False):
    rows = set()
    for m, n in zip(choices(z, only_a), choices(w, only_a), strict=True):
        for x, y in zip(m, n, strict=True):
            if predicate(x, y):
                rows.add((x, y))
                break
        else:
            return None
    return rows


def a_lines():
    basis = [tuple(K(int(i == j)) for i in INDICES) for j in range(1, 5)]
    planes = []
    for i in (0, 1):
        cols = [omit(A, e, i) for e in basis]
        planes.append([tuple(c[j] + c[k] for c in cols) for j, k in PAIRS])
    for x, y in product(*planes):
        for j, k in combinations(range(4), 2):
            det = x[j] * y[k] - x[k] * y[j]
            if safe(det, K(0)):
                break
        else:
            raise AssertionError(("missing pivot", x, y))
        line = []
        for h in range(4):
            if h in (j, k):
                continue
            r = [K(0)] * 4
            r[h] = det
            r[j] = x[k] * y[h] - x[h] * y[k]
            r[k] = x[h] * y[j] - x[j] * y[h]
            line.append((K(0), *r))
        yield tuple(line)


def key(y):
    # Immutable, presentation-independent dictionary key.
    return tuple(tuple(sorted(x.items())) for x in y)


def primitive(y):
    # A scalar divided out here cannot vanish at a true specialization
    # since there the original homogeneous sum must be nonzero.
    h = K(0)
    for x in y:
        if x:
            h = h.gcd(x)
    if next(x for x in y if x).LC < 0:
        h = -h
    return tuple(x.exquo(h) for x in y)


def point(line, x, y):
    return tuple(y * p - x * q for p, q in zip(*line, strict=True))


def generate(stats):
    candidates = {}
    for only_a, lines in ((False, b_lines()), (True, a_lines())):
        for vecs in lines:
            stats["lines"] += 1
            line = tuple(tuple(map(K, v)) for v in vecs)
            if not any(map(sum, line)) or all(map(on_mid, line)):
                stats["skipped_lines"] += 1
                continue
            for i in INDICES:
                rows = cut(*(omit(A, w, i) for w in line), safe, only_a)
                if rows is not None:
                    break
            else:
                raise AssertionError(("uncut line", line))
            for x, y in rows:
                r = point(line, x, y)
                if not sum(r) or on_mid(r):
                    continue
                w = primitive(chart(A, r))
                candidates[key(w)] = w
    require(stats["lines"] == 400, stats)
    stats["curves"] = len(candidates)
    return candidates.values()


def allowed(f, z):
    # A true dependence is nonzero with at most one zero coordinate.
    if sum(mask(f, x) == 0 for x in z) > 1:
        return 1
    possible = 1
    for row in choices(z):
        joint = 0
        for x in row:
            joint = gcd(joint, mask(f, x))
            if joint == 1:
                break
        if not joint:
            return 0
        possible = lcm(possible, joint)
    return possible


def locations(y):
    charts = [omit(A, y, i) for i in INDICES]
    if any(sum(not x for x in z) > 1 for z in charts):
        return
    for z in charts:
        rows = list(choices(z))
        if all(any(eq) for eq in rows):
            break
    else:
        require(in_triangle(y), ("unrestricted outsider", y))
        yield None
        return
    # Every possible parameter is a root of at least one of these
    # factors, since every disjunct has a nonzero polynomial in this chart.
    fs = {f for eq in rows for f in factors(next(x for x in eq if x))}
    for f in fs:
        u, v, s = base(y)
        if small(f) or not mask(f, s) or not (mask(f, u - s) or mask(f, v - s)):
            continue
        m = 0
        for v in charts:
            m = gcd(m, allowed(f, v))
            if m == 1:
                break
        if m != 1:
            yield f


def outside(f, y):
    u, v, s = base(y)
    return not any(
        not mask(f, u - i * s) and not mask(f, v - j * s)
        for i in range(3)
        for j in range(3 - i)
    )


def compatible(f, y, w, m):
    for i, j in PAIRS:
        if m == 1:
            break
        m = gcd(m, allowed(f, mixed(A, y, w, i, j)))
    return m


def force_mid(f, y):
    def nonsingular(x, u):
        return gcd(mask(f, x), mask(f, u)) == 1

    for i, j in PAIRS:
        rows = cut(*(mixed(A, y, q, i, j) for q in MID), nonsingular)
        if rows is not None:
            break
    else:
        raise AssertionError(("uncut midpoint", f, y))
    for x, u in rows:
        if not mask(f, u):
            continue
        q = point(MID, x, u)
        m = compatible(f, y, q, 0)
        for i in INDICES:
            if m == 1:
                break
            m = gcd(m, allowed(f, omit(A, q, i)))
        if m != 1:
            yield q, m


def inspect(f, y, pts, stats):
    # With five further sites and at most two on M_12, we need a
    # triangle including y. With no fourth vertex one needs M_12.
    neighbors = {}
    for w, m in pts.items():
        if w == y:
            continue
        d = compatible(f, y, w, m)
        if d != 1:
            neighbors[w] = d
    stats["neighbors"] += len(neighbors)
    edges = {}
    for w, z in combinations(neighbors, 2):
        d = compatible(f, w, z, gcd(neighbors[w], neighbors[z]))
        if d != 1:
            edges[w, z] = d
    if not edges:
        return
    stats["triangles"] += len(edges)
    for w, z, b in combinations(neighbors, 3):
        d = gcd(edges.get((w, z), 1), edges.get((w, b), 1), edges.get((z, b), 1))
        require(d == 1, ("four off line", f, y, w, z, b, d))
    for q, m in force_mid(f, y):
        for (w, z), d in edges.items():
            h = compatible(f, z, q, compatible(f, w, q, gcd(m, d)))
            require(h == 1, ("triangle and midpoint", f, y, w, z, q, h))


def main():
    stats = Counter()
    pool = defaultdict(dict)
    for y in generate(stats):
        for f in locations(y):
            pool[f][key(y)] = y
    general = pool.pop(None, {})
    stats["general"] = len(general)
    degrees = Counter(f.degree() for f in pool)
    for f, group in pool.items():
        choices_here = {k: (v, 0) for k, v in chain(general.items(), group.items())}
        for g, other in pool.items():
            if g == f:
                continue
            m = mask(f, g)
            if m == 1:
                continue
            stats["ordered_collisions"] += 1
            for k, w in other.items():
                choices_here[k] = (w, lcm(choices_here.get(k, (w, 1))[1], m))
        pts = {w: m for w, m in choices_here.values()}
        for y in group.values():
            if outside(f, y):
                stats["outsiders"] += 1
                inspect(f, y, pts, stats)
    return {
        "prime_strictly_above": LIMIT,
        "degrees": dict(degrees),
        "polynomials": sorted(map(str, pool)),
        "totals": dict(stats),
        "four_off_line": 0,
        "triangle_with_midpoint": 0,
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
