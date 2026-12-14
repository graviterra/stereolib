"""Exact finite obstruction for an affine half with four hidden bits.

Run with Python 3.10+ and no input. See halfcover-all.tex in the ring motion
manuscript for the reduction. No bound on ring length is supplied to the search.
Support and sign patterns are bit sets. A tiling is a tuple of (support, cells).
The entries of a cell are the negative signs, restricted to its support.
"""

import json
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, permutations, product
from math import gcd


def profiles(k):
    """Multisets of incidence columns, modulo relabeling the k supports."""
    points = (0, 1, 2, 4, 3, 5, 6, 7)[:k]
    types = sorted(
        {
            sum((((i & v).bit_count() + a) % 2) << j for j, i in enumerate(points))
            for v, a in product(range(8), range(2))
        }
        - {0}
    )

    def permute(mask, p):
        return sum(((mask >> i) & 1) << j for j, i in enumerate(p))

    group = []
    for p in permutations(range(k)):
        if all(permute(x, p) in types for x in types):
            group.append(tuple(permute(x, p) for x in types))

    def visit(columns, indices, supports):
        n = len(columns)
        sizes = tuple(s.bit_count() for s in supports)
        scale = 1 << max(2, max(sizes))
        # Even after adding columns, at most one support can exceed 1/4.
        upper = sum(min(3 * (scale >> d), scale // 4) for d in sizes)
        if min(sizes) <= 2:
            upper += scale // 4
        if upper < scale:
            return
        if (
            n >= 4
            and min(sizes) >= 2
            and len(set(supports)) == k
            and all(s & t for s, t in combinations(supports, 2))
        ):
            maximal = tuple(
                not any(s != t and t & s == s for t in supports) for s in supports
            )
            if all(not x or d >= 4 for x, d in zip(maximal, sizes)) and (
                sum(
                    (2 if x or d < 4 else 3) * (scale >> d)
                    for x, d in zip(maximal, sizes)
                )
                >= scale
            ):
                yield supports, sizes, maximal
        for i, a in enumerate(types):
            if columns and a < columns[-1]:
                continue
            # Each pattern on repeated columns must receive equal weighted mass.
            if 2 ** (1 + columns.count(a)) > 3 * a.bit_count():
                continue
            ids = indices + (i,)
            more = columns + (a,)
            if any(tuple(sorted(p[j] for j in ids)) < more for p in group):
                continue
            yield from visit(
                more,
                ids,
                tuple(s | (((a >> j) & 1) << n) for j, s in enumerate(supports)),
            )

    yield from visit((), (), (0,) * k)


def multiplicities(sizes, maximal):
    """Exact masses after clearing the common power-of-two denominator."""
    weights = tuple(1 << (max(sizes) - d) for d in sizes)
    choices = [
        (2,) if x else (1, 2) if d < 4 else (1, 2, 3) for x, d in zip(maximal, sizes)
    ]
    for c in product(*choices):
        if sum(v * w for v, w in zip(c, weights)) != 1 << max(sizes):
            continue
        if sum(v == 2 and d == 2 for v, d in zip(c, sizes)) <= 1:
            yield c, weights


@cache
def subs(s):
    if not s:
        return (0,)
    rest = subs(s & (s - 1))
    return rest + tuple(x + (s & -s) for x in rest)


def shapes(s, c, maximal):
    """Translate a cell to zero, anchoring the unpaired cell for triples."""
    if c == 1:
        yield (0,)
    elif c == 2:
        for h in subs(s):
            if h and (not maximal or h.bit_count() % 2):
                yield 0, h
    elif s.bit_count() % 2 == 0:
        for h in subs(s):
            if 0 < h < (s ^ h):
                yield 0, h, s ^ h


def balanced_shapes(supports, i, maximal, c, weights):
    """Can the other supports cancel each Walsh coefficient separately?"""
    s = supports[i]
    checks = []
    for u in subs(s):
        if u:
            mass = sum(
                a * w
                for a, w, t in zip(c, weights, supports)
                if t != s and (t & u) == u
            )
            if mass < c[i] * weights[i]:
                checks.append((u, mass // weights[i]))
    for shape in shapes(s, c[i], maximal[i]):
        if all(
            abs(sum((-1) ** ((x & u).bit_count() % 2) for x in shape)) <= budget
            for u, budget in checks
        ):
            yield shape


def tilings(supports, sizes, maximal, c, weights):
    options = []
    for i in range(len(supports)):
        candidates = list(balanced_shapes(supports, i, maximal, c, weights))
        if not candidates:
            return
        options.append(candidates)

    def place(left, used, placed):
        if not left:
            yield tuple(sorted(placed))
            return

        def cost(i):
            return len(options[i]) << ((supports[i] & used).bit_count()), -sizes[i], i

        i = min(left, key=cost)
        s = supports[i]
        checks = [(s & t, p) for t, ps in placed for p in ps]
        good = {x for x in subs(s) if all((x ^ p) & u for u, p in checks)}
        for shape in options[i]:
            # Flip fresh parameters to put this anchor at zero there.
            for z in subs(s & used):
                if any((z ^ x) not in good for x in shape):
                    continue
                if c[i] == 2 and z > (z ^ shape[1]) and not shape[1] & ~used:
                    continue
                cells = tuple(sorted(x ^ z for x in shape))
                yield from place(left - {i}, used | s, placed + ((s, cells),))

    yield from place(set(range(len(supports))), 0, ())


X, Y, Z = range(3)


def compatible(u, v):
    """Targets X,Y,Z of two half-sums, with their supports and cycle parities."""
    a, s, f = u
    b, t, g = v
    if a == b and s == t:
        return True
    overlap = (s & t).bit_count()
    if overlap >= 2 or (a == b and a != X and overlap == 1):
        return True
    # With a common sign, eliminate it by addition or subtraction.
    return f ^ g == ((3, 2, 1), (2, 3, 0), (1, 0, 3))[a][b]


def sides(tiling, m):
    maxima = [s for s, _ in tiling if all(t == s or (t & s) != s for t, _ in tiling)]
    # Exchange the two cycles to put the last position on the left.
    for right in range(1 << (m - 1)):

        def parity(s, right=right):
            return (s & ~right).bit_count() % 2 + 2 * ((s & right).bit_count() % 2)

        roles = []
        for s, ps in tiling:
            p = parity(s)
            if len(ps) == 1:
                continue
            if p == 3:
                if s.bit_count() == 2 or not any(q ^ s in ps for q in ps):
                    break
                if len(ps) == 2:
                    continue
                a = next(q for q in ps if q ^ s in ps)
                b = next(q for q in ps if q ^ s not in ps)
            elif len(ps) == 3:
                break
            else:
                a, b = ps
            j = (right ^ a ^ b) & s
            roles.extend(
                (
                    (X if p & 1 else Y, s ^ j, parity(s ^ j)),
                    (X if p & 2 else Z, j, parity(j)),
                )
            )
        else:
            if any(a == X and not s for a, s, _ in roles):
                continue
            if any(not compatible(u, v) for u, v in combinations(roles, 2)):
                continue
            if any(
                s and (s & u).bit_count() < 1 + (a == X)
                for u in maxima
                for a, s, _ in roles
            ):
                continue
            if any(
                len({s for a, s, _ in roles if a == b and s.bit_count() == 1}) >= 2
                for b in (X, Y, Z)
            ):
                continue
            if any(
                len({a for a, s, _ in roles if s == t}) >= 2
                for _, t, _ in roles
                if t.bit_count() <= 1
            ):
                continue
            yield right


def extend(basis, row):
    """Echelon form over the rationals using integer rows."""
    for i, b in basis:
        if row[i]:
            row = tuple(v * b[i] - u * row[i] for v, u in zip(row, b))
            divisor = gcd(*row)
            if divisor > 1:
                row = tuple(x // divisor for x in row)
    if not any(row):
        return basis
    j = next(j for j, v in enumerate(row) if v)
    if row[j] < 0:
        row = tuple(-x for x in row)
    return (*basis, (j, row))


def signature(basis, m):
    """Exact integer encoding of the null-space forms, for small signed sums."""
    n = m + 3
    free = sorted(set(range(n)) - {j for j, _ in basis})
    # Rows of a null-space basis. All denominators cleared together.
    v = [None] * n
    for i, j in enumerate(free):
        v[j] = [int(k == i) for k in range(len(free))]
    for j, r in reversed(basis):
        new = [
            -sum(x * v[i][k] for i, x in enumerate(r) if x and i != j)
            for k in range(len(free))
        ]
        if r[j] != 1:
            v = [[x * r[j] for x in b] if b is not None else None for b in v]
        v[j] = new
    # Every tested form has coefficients of absolute value at most two.
    base = 1 + 2 * sum(abs(x) for b in v for x in b)
    return [sum(x * base**i for i, x in enumerate(b)) for b in v]


def forced_count(w):
    """Count full sign assignments after pinning the first left endpoint."""
    x, y, z = w[-3:]
    targets = Counter(-a - b for a in (x, y) for b in (x, z, -x, -z))
    sums = [0]
    for a in w[:-3]:
        sums.extend([a + b for b in sums])
    counts = Counter(sums)
    return sum(
        z * counts[a] * counts[a + t] for a in counts for t, z in targets.items()
    )


@lru_cache(16384)
def reject(basis, m):
    if any(j <= m and sum(bool(x) for x in row) == 1 for j, row in basis):
        return "degenerate"
    w = signature(basis, m)
    x, y, z = w[m:]
    if (
        len({abs(x), abs(y), abs(z)}) < 3
        or len(set(map(abs, w[:m]))) < m
        or 0 in w[: m + 1]
    ):
        return "degenerate"
    targets = {abs(a + b) for a in (x, y) for b in (x, z, -x, -z)}
    if any(abs(a) in targets for a in w[:m]):
        return "singleton"
    total = forced_count(w)
    if total < 2 << m:
        raise ArithmeticError("missing required solutions", w, total)
    if total > 2 << m:
        return "extras"
    raise ArithmeticError("unexcluded candidate", w, basis)


def row_options(s, ps, right, prev):
    """All choices for the relative sign of the two heavy endpoint pairs."""
    l = (s & ~right).bit_count() % 2
    r = (s & right).bit_count() % 2

    def row(p, beta):
        neg = p ^ (right if beta < 0 else 0)
        ordinary = tuple(
            (-1) ** (((neg >> j) & 1) + (s & prefix).bit_count()) if s >> j & 1 else 0
            for j, prefix in enumerate(prev)
        )
        return ordinary + (l - beta * r, 1 - l, beta * (1 - r))

    if l and r:
        if len(ps) == 1:
            yield (row(ps[0], -1),)
        else:
            a = next(q for q in ps if (q ^ s) in ps)
            yield (row(a, 1),) + tuple(row(q, -1) for q in ps if (q ^ s) not in ps)
    else:
        for beta in (1, -1):
            yield tuple(row(p, beta if i == 0 else -beta) for i, p in enumerate(ps))


def test_orders(tiling, right, m, counts):
    left_ids = [j for j in range(m) if not right >> j & 1]
    right_ids = [j for j in range(m) if right >> j & 1]
    seen = set()
    for left_order, right_order in product(
        permutations(left_ids), permutations(right_ids)
    ):
        counts["orders"] += 1
        prev = [0] * m
        for side in (left_order, right_order):
            u = 0
            for j in side:
                prev[j] = u
                u |= 1 << j
        options = tuple(
            tuple(row_options(s, ps, right, prev))
            for s, ps in sorted(tiling, key=lambda u: -len(u[1]))
        )
        if options in seen:
            continue
        seen.add(options)
        counts["distinct_menus"] += 1

        def test(i, basis, options=options):
            if i == len(options):
                counts[reject(basis, m)] += 1
                return
            for rows in options[i]:
                enlarged = basis
                for v in rows:
                    enlarged = extend(enlarged, v)
                test(i + 1, enlarged)

        test(0, ())


def search(k):
    counts = Counter()
    by_size = Counter()
    for supports, sizes, maximal in profiles(k):
        counts["families"] += 1
        m = max(supports).bit_length()
        for c, weights in multiplicities(sizes, maximal):
            counts["multiplicities"] += 1
            for tiling in tilings(supports, sizes, maximal, c, weights):
                counts["tilings"] += 1
                for right in sides(tiling, m):
                    counts["cycle_assignments"] += 1
                    by_size[m] += 1
                    test_orders(tiling, right, m, counts)
    return {**counts, "assignments_by_active_size": dict(by_size), "unexcluded": 0}


def self_test():
    """Known nonzero kernels, dependent rows and direct physical counting."""
    for m in range(2, 6):
        n = m + 3
        # A redundant row with a different leading sign exercises elimination.
        basis = ()
        for j in range(m):
            r = tuple(
                2 * int(i == j) - int(i == j + 1) + int(i == n - 1) for i in range(n)
            )
            basis = extend(basis, r)
            if extend(basis, tuple(-a for a in r)) != basis:
                raise ArithmeticError("failed elimination")
        w = signature(basis, m)
        if not any(w) or any(sum(a * b for a, b in zip(row, w)) for _, row in basis):
            raise ArithmeticError("failed back substitution")
        for sample in (w, list(range(1, n + 1)), [0] * n):
            x, y, z = sample[m:]
            arms = [a for v in sample[:m] for a in (v, -v)] + [
                x + y,
                x - y,
                -x + z,
                -x - z,
            ]
            direct = sum(
                sum(a * b for a, b in zip(arms, (*signs[: 2 * m], 1, *signs[2 * m :])))
                == 0
                for signs in product((-1, 1), repeat=2 * m + 3)
            )
            if forced_count(sample) != direct:
                raise ArithmeticError("wrong count", sample, direct)


if __name__ == "__main__":
    self_test()
    print(json.dumps({k: search(k) for k in range(4, 9)}, sort_keys=True, indent=2))
