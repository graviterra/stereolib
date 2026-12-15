"""Exclude a stable quintuple among nine sites for every prime p > 419.

An affine dependence on each five sites must have one of the three forms
in Theorem 1.6 of Iglesias-Valiño and Santos, arXiv:1908.08933v3, pp. 3–6.
We assume every five span and there are no three collinear sites. For each
type C anchor we generate an overestimate of the possible sixth sites.
Four more sites would form a clique for one and the same prime.

An integer encodes the primes dividing it, with 0 representing all primes
and 1 representing none. Union is lcm and intersection is gcd, even for 0.
The moment test is only necessary. False positives are safe throughout.
Run with python3 -BO. No third-party packages or input files are used.
"""

import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product
from math import gcd, lcm, prod

# Table 1 on p. 5 of https://arxiv.org/pdf/1908.08933v3, in source order.
STABLE = (
    (9, 1, -2, -3, -5),
    (9, 2, -1, -4, -6),
    (12, 3, -4, -5, -6),
    (12, 2, -3, -4, -7),
    (9, 4, -2, -3, -8),
    (12, 1, -2, -3, -8),
    (12, 3, -1, -6, -8),
    (15, 4, -5, -6, -8),
    (12, 2, -1, -4, -9),
    (10, 6, -2, -5, -9),
    (15, 1, -2, -5, -9),
    (12, 5, -3, -4, -10),
    (15, 2, -3, -4, -10),
    (6, 4, 3, -1, -12),
    (7, 5, 3, -1, -14),
    (9, 7, 1, -3, -14),
    (15, 7, -3, -5, -14),
    (8, 5, 3, -1, -15),
    (10, 6, 1, -2, -15),
    (12, 5, 2, -4, -15),
    (9, 6, 4, -1, -18),
    (9, 6, 5, -2, -18),
    (12, 9, 1, -4, -18),
    (10, 7, 4, -1, -20),
    (10, 8, 3, -1, -20),
    (10, 9, 4, -3, -20),
    (12, 10, 1, -3, -20),
    (12, 8, 5, -1, -24),
    (15, 10, 6, -1, -30),
)
LIMIT = 419
SMALL = prod(i for i in range(2, LIMIT + 1) if all(i % j for j in range(2, i)))
INDICES = range(5)
PAIRS = tuple(combinations(INDICES, 2))
# Different orders of each pair matter. Exchanging the two pairs does not.
DOUBLES = tuple((i, j, k, l) for i, j, k, l in permutations(INDICES, 4) if i < k)


def require(condition, witness):
    if not condition:
        raise AssertionError(witness)


def large(n):
    """Remove all powers of primes through LIMIT, preserving the zero sentinel."""
    n = abs(n)
    if not n:
        return 0
    while n > LIMIT:
        g = gcd(n, SMALL)
        if g == 1:
            return n
        n //= g
    return 1


def primitive(row):
    """Divide out common factors with first nonzero entry positive."""
    g = gcd(*row)
    require(g != 0, row)
    if next(x for x in row if x) < 0:
        g = -g
    return tuple(x // g for x in row)


def moments(z):
    s2, s3, s4, s5 = (sum(x**i for x in z) for i in range(2, 6))
    return s2**2, s4, s2**3, s3**2, s2 * s3, s5


SIGNATURES = tuple(map(moments, STABLE))


def admissible(z, include_stable):
    # Permutation and overall sign do not affect the tests.
    z = tuple(sorted(z))
    return _admissible(min(z, tuple(-x for x in reversed(z))), include_stable)


@cache
def _admissible(z, include_stable):
    if z.count(0) >= 2:
        return 1  # A nonzero dependence on at most three sites.
    allowed = 1
    for i, j in PAIRS:
        # Type A, including a zero entry with two opposite pairs.
        allowed = lcm(allowed, large(z[i] + z[j]))
        if allowed == 0:
            return 0
    for i, j, k, l in DOUBLES:
        # Type B, two disjoint pairs in ratio -2.
        allowed = lcm(allowed, large(gcd(z[i] + 2 * z[j], z[k] + 2 * z[l])))
        if allowed == 0:
            return 0
    if include_stable and 0 not in z:
        # Type C. In each homogeneous pair of power sums the cross product
        # must vanish modulo p. No division by a moment is needed.
        u, v, w, x, y, z5 = moments(z)
        for a, b, c, d, e, f in SIGNATURES:
            g = gcd(u * b - v * a, w * d - x * c, y * f - z5 * e)
            allowed = lcm(allowed, large(g))
            if allowed == 0:
                return 0
    return allowed


def omit(anchor, t, i):
    """Dependence of the new site and all anchor sites except i.

    In homogeneous coordinates the new site is sum(t_j P_j) / sum(t).
    Add a multiple of the anchor dependence to eliminate coordinate i.
    """
    return tuple(anchor[i] * t[j] - anchor[j] * t[i] for j in INDICES if j != i) + (
        -anchor[i] * sum(t),
    )


def insert_zero(row, i):
    return row[:i] + (0,) + row[i:]


def b_lines():
    # In the chart t_i = 0 use the first four entries of a B dependence.
    # The fifth is fixed by zero total. Both pair parameters are free.
    for i in INDICES:
        for j, k, l, m in DOUBLES:
            left, right = [1] * 5, [1] * 5
            left[j], left[k], left[l], left[m] = -2, 1, 0, 0
            right[j], right[k], right[l], right[m] = 0, 0, -2, 1
            yield insert_zero(tuple(left[:4]), i), insert_zero(tuple(right[:4]), i)


def pivot(u, v):
    """Find a minor invertible over *every* field in scope."""
    for i, j in combinations(range(len(u)), 2):
        det = u[i] * v[j] - u[j] * v[i]
        if large(det) == 1:
            return i, j, det
    raise AssertionError(("no universal pivot", u, v))


def a_lines(anchor):
    # All five omissions have type A. Choose one equation on each of the
    # first two omissions and intersect their planes in the chart t_0 = 0.
    basis = [tuple(int(j == k) for j in INDICES) for k in range(1, 5)]
    planes = []
    for i in (0, 1):
        cols = [omit(anchor, t, i) for t in basis]
        planes.append([tuple(c[j] + c[k] for c in cols) for j, k in PAIRS])
    for u, v in product(*planes):
        i, j, det = pivot(u, v)
        vectors = []
        for k in range(4):
            if k in (i, j):
                continue
            t = [0] * 4
            t[k] = det
            t[i] = u[j] * v[k] - u[k] * v[j]
            t[j] = u[k] * v[i] - u[i] * v[k]
            for row in (u, v):
                require(sum(x * y for x, y in zip(row, t, strict=True)) == 0, t)
            require(large(gcd(*t)) == 1, t)
            vectors.append(primitive((0, *t)))
        yield tuple(vectors)


def cuts(z, w):
    # On this projective line choose one necessary linear equation per
    # family, valid for all p > 419. A zero form cannot constrain the line.
    forms = set()
    for i, j in PAIRS:
        form = z[i] + z[j], w[i] + w[j]
        if large(gcd(*form)) != 1:
            return None
        forms.add(primitive(form))
    for i, j, k, l in DOUBLES:
        for a, b in ((i, j), (k, l)):
            form = z[a] + 2 * z[b], w[a] + 2 * w[b]
            if large(gcd(*form)) == 1:
                forms.add(primitive(form))
                break
        else:
            return None
    return forms


def cut_line(anchor, left, right):
    # Each chart has one common zero entry, so independence here also
    # proves independence modulo the anchor, whose entries are units.
    require(any(x == y == 0 for x, y in zip(left, right, strict=True)), (left, right))
    pivot(left, right)
    for i in INDICES:
        forms = cuts(omit(anchor, left, i), omit(anchor, right, i))
        if forms is not None:
            for u, v in sorted(forms):
                t = tuple(v * x - u * y for x, y in zip(left, right, strict=True))
                require(large(gcd(*t)) == 1, t)
                yield primitive(t)
            return
    raise AssertionError(("free line", anchor, left, right))


def register(sites, anchor, t, include_stable):
    # If sum(t) vanishes modulo p this candidate cannot be a point for p.
    # Leaving those primes in the mask is harmless unless the sum is
    # identically zero, when the candidate can be discarded immediately.
    if sum(t) == 0:
        return
    allowed = 0
    for i in INDICES:
        allowed = gcd(allowed, admissible(omit(anchor, t, i), include_stable))
        if allowed == 1:
            return
    # A common chart merges candidates from different omissions. Its sum
    # is anchor[0] * sum(t), a unit at every genuinely represented prime.
    chart = primitive(tuple(anchor[0] * t[i] - anchor[i] * t[0] for i in INDICES))
    sites[chart] = lcm(sites.get(chart, 1), allowed)


def extensions(anchor):
    sites = {}
    # If a mixed quintuple has type C, its ordered dependence specifies
    # the point in the chart omitting the corresponding anchor site.
    for row in STABLE:
        for perm in permutations(row):
            for i in INDICES:
                register(sites, anchor, insert_zero(perm[:4], i), True)
    # Otherwise the omissions are A or B. If one is B its line occurs
    # below. With all A, one of the 100 plane intersections applies.
    line_count = cut_count = 0
    for family in (b_lines(), a_lines(anchor)):
        for left, right in family:
            line_count += 1
            for t in cut_line(anchor, left, right):
                cut_count += 1
                register(sites, anchor, t, False)
    require(line_count == 400, (anchor, line_count))
    return sites, cut_count


def compatible(anchor, t, u, allowed):
    # Test each triple of old sites together with the two new sites. After
    # deleting i the jth entry moves to j-1. If both j entries vanish, all
    # five sites lie in the plane through the three old sites.
    for i, j in PAIRS:
        v, w = omit(anchor, t, i), omit(anchor, u, i)
        a, b = v[j - 1], w[j - 1]
        if not (a or b):
            return 1
        z = tuple(a * w[k] - b * v[k] for k in range(4) if k != j - 1)
        z += (-b * v[4], a * w[4])
        # At a valid prime at least one of a,b is nonzero, and v[4],w[4]
        # are units. Thus removing a common integer factor loses no case.
        allowed = gcd(allowed, admissible(primitive(z), True))
        if allowed == 1:
            break
    return allowed


def clique_counts(anchor, sites):
    """Enumerate increasing cliques, intersecting all prime conditions."""
    edges = {}
    for t, u in combinations(sites, 2):
        common = gcd(sites[t], sites[u])
        if common != 1:
            mask = compatible(anchor, t, u, common)
            if mask != 1:
                edges[t, u] = mask
    counts = Counter()

    def extend(prefix, remaining, mask):
        for i, t in enumerate(remaining):
            common = gcd(mask, sites[t])
            for u in prefix:
                common = gcd(common, edges.get((u, t), 1))
                if common == 1:
                    break
            if common == 1:
                continue
            group = prefix + (t,)
            counts[len(group)] += 1
            require(len(group) < 4, ("possible nine", anchor, group, common))
            extend(group, remaining[i + 1 :], common)

    extend((), list(sites), 0)
    require(counts[1] == len(sites) and counts[2] == len(edges), anchor)
    return [counts[k] for k in range(1, 5)]


def main():
    require(len(set(STABLE)) == 29 and len(DOUBLES) == 60, "input size")
    records = []
    for anchor in STABLE:
        require(sum(anchor) == 0 and gcd(*anchor) == 1, anchor)
        require(all(0 < abs(x) <= LIMIT for x in anchor), anchor)
        require(all(large(anchor[i] + anchor[j]) == 1 for i, j in PAIRS), anchor)
        sites, cut_count = extensions(anchor)
        records.append(
            {
                "anchor": anchor,
                "line_cuts": cut_count,
                "unrestricted_masks": sum(x == 0 for x in sites.values()),
                "cliques": clique_counts(anchor, sites),
            }
        )
        _admissible.cache_clear()
    return {
        "prime_strictly_above": LIMIT,
        "anchors": len(records),
        "ordered_C_candidates": len(records) * 29 * 120 * 5,
        "lines": len(records) * 400,
        "line_cuts": sum(row["line_cuts"] for row in records),
        "cliques": [sum(row["cliques"][k] for row in records) for k in range(4)],
        "records": records,
    }


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
