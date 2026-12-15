"""Exclude a ten containing an uncovered six when every five is of type A.

Run with python3 -BO and SymPy.  Seed numbers and minor coordinates come
from check_ring_uncovered_sixes.py.  Every specialization with p > 419 is
covered by the rank checks, the resultant tests and finite replays below.
See sixth-extensions.tex for the derivation and interpretation of the counts.
"""

import json
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations
from math import gcd, lcm

import sympy as sp
from check_ring_stable_quintuples import LIMIT, large, require
from check_ring_uncovered_sixes import seeds, unit
from sympy.polys.euclidtools import dup_resultant
from sympy.polys.factortools import dup_zz_factor

OLD = range(6)
FRAME = range(2, 6)
PAIRS = tuple(combinations(OLD, 2))
COVERS = PAIRS + tuple(combinations(OLD, 3))
X, B = sp.symbols("X B")
CURVES = (240, 260, 263, 563, 572, 607, 610, 1153, 1437)


def identity(expr, basis, sy):
    """Check ideal membership with no division by a prime in scope."""
    if expr == 0:
        return
    q, rem = sp.reduced(expr, basis, *sy, domain=sp.QQ)
    require(
        not rem
        and sp.expand(expr - sum(u * v for u, v in zip(q, basis, strict=True))) == 0,
        expr,
    )
    require(all(unit(sp.Poly(f, *sy).clear_denoms()[0]) for f in (*q, expr)), expr)


def chart(index, sy):
    """Return the parameter, common denominator, its inverse, and coordinates."""
    a, b, c = sy[:3]
    t = X
    if index == 240:
        return c, 1, 1, (-B * t, B, t)
    if index in (260, 263):
        u = t * (1 - t) / (2 * t - 1)
        v = t + u
        return (
            b - a,
            2 * t - 1,
            2 * a + 2 * b - 1,
            (u, v, v * t if index == 260 else v * (1 - v - u)),
        )
    if index == 563:
        return b, t, 2 - b * c, (1 - 1 / t, t, (2 * t - 1) / t**2)
    if index == 572:
        return c, t + 1, 1 - a, (t / (t + 1), t * t - 1, t)
    if index == 607:
        w = t * t / (t - 1)
        return a, t - 1, c - a - 1, (t, w * w - t * t, w)
    if index == 610:
        v = (2 * t**3 + t * t) / (t + 1) ** 2
        return (
            c,
            t + 1,
            2 * c * c - c + 1 - b * (c + 1),
            (v * (t + 1) - 2 * t * t, v, t),
        )
    d = sy[3]
    if index == 1153:
        w = (1 - t - t * t) / (1 - t)
        return d / c, 1 - t, 2 + d / c - c, (-t / (1 - t), -w * t * (1 + t), w, t * w)
    require(index == 1437, index)
    v = 1 / (t * t - t + 1)
    return d, t * (t * t - t + 1), b * c, (t * v, v, 1 / t, t)


def curve_minors(index, sy, d, basis):
    value, den, inv, coords = chart(index, sy)
    # Only 1153 uses a quotient as the parameter. Its denominator c is
    # the negative of a nonzero minor in this chart.
    if index == 1153:
        require(d[0, 4] == -sy[2], d)

    def prove(f):
        num, bot = sp.fraction(sp.cancel(f))
        if index == 1153:
            bot = sp.Poly(bot, sy[2])
            require(bot.is_monomial and unit(bot.LC()), bot)
        else:
            require(bot.is_Integer and unit(bot), bot)
        identity(num, basis, sy)

    prove(sp.sympify(den).subs(X, value) * inv - 1)
    if index == 240:
        require(d[2, 4] == -sy[2] and d[2, 5] == sy[2] - 1, d)
        prove(sy[1] ** 2 - sy[1] - 1)
    for sym, formula in zip(sy, coords, strict=True):
        formula = sp.cancel(formula)
        # Every individual denominator divides this known unit.
        test = sp.Poly(sp.cancel(den**4 / sp.denom(formula)), X)
        require(unit(test.clear_denoms()[0]), formula)
        prove((sp.numer(formula) - sp.denom(formula) * sym).subs({X: value, B: sy[1]}))
    rows = {
        k: sp.cancel(v.subs(dict(zip(sy, coords, strict=True)))) for k, v in d.items()
    }
    scale = sp.lcm([sp.denom(u) for u in rows.values()])
    require(unit(sp.Poly(sp.cancel(den**4 / scale), X).clear_denoms()[0]), scale)
    result = {}
    for k, v in rows.items():
        p = sp.Poly(sp.cancel(v * scale), X, B, domain=sp.ZZ)
        require(p.degree(B) <= int(index == 240), p)
        result[k] = tuple(
            int(p.nth(i, j))
            for i in range(max(0, p.degree(X)) + 1)
            for j in range(1 + int(index == 240))
        )
    return result


def isolated_minors(sy, d, basis):
    """All discrete bases are triangular with a single univariate equation."""
    f = max((h for h in basis if len(h.free_symbols) == 1), key=sp.total_degree)
    x = next(iter(f.free_symbols))
    sub = {x: X}
    for h in basis:
        if h == f:
            continue
        (y,) = h.free_symbols - {x}
        require(h.coeff(y) == 1, h)
        sub[y] = sp.expand((y - h).subs(x, X))
    require(
        set(sub) == set(sy) and all(e.free_symbols <= {X} for e in sub.values()), basis
    )
    rows = {k: sp.Poly(v.subs(sub), X, domain=sp.QQ) for k, v in d.items()}
    scale = lcm(*(int(p.clear_denoms()[0]) for p in rows.values()))
    require(unit(scale), scale)
    data = {
        k: tuple(int(scale * x) for x in reversed(p.all_coeffs()))
        for k, p in rows.items()
    }
    p = sp.Poly(f, x, domain=sp.QQ)
    den, p = p.clear_denoms(convert=True)
    require(unit(den), p)
    factors = split(tuple(map(int, reversed(p.all_coeffs()))))
    for factor in factors:
        yield specialize(data, factor)


def specialize(data, f):
    """Replace x by t/lead(f), making the modulus monic in t."""
    n = len(f) - 1
    lead = f[-1]
    require(unit(lead), f)
    modulus = tuple(v * lead ** (n - 1 - i) for i, v in enumerate(f[:-1])) + (1,)
    degree = max(map(len, data.values())) - 1
    out = {}
    for key, row in data.items():
        a = [v * lead ** (degree - i) for i, v in enumerate(row)]
        while len(a) > n:
            top = a.pop()
            for j, v in enumerate(modulus[:-1]):
                a[len(a) - n + j] -= top * v
        out[key] = tuple(a)
    return modulus, out


def golden_specializations(data, f):
    """Combine root c of f and b²=b+1 by the primitive element X=c+kb."""
    for k in range(1, 10):
        expr = sum(u * (X - k * B) ** i for i, u in enumerate(f))
        h = sp.rem(expr, B * B - B - 1, B).expand()
        a, b = h.subs(B, 0), h.coeff(B)
        norm = a * a + a * b - b * b
        if unit(sp.resultant(b, norm, X)):
            break
    else:
        raise AssertionError(f)
    poly = sp.Poly(norm, X, domain=sp.ZZ)
    for factor in split(tuple(map(int, reversed(poly.all_coeffs())))):
        mod = sum(u * X**i for i, u in enumerate(factor))
        beta = sp.rem(-a * sp.invert(b, mod, X), mod, X)
        require(sp.rem(a + b * beta, mod, X) == 0, mod)
        c = X - k * beta
        out = {}
        for key, row in data.items():
            expr = sum(v * c ** (i // 2) * beta ** (i % 2) for i, v in enumerate(row))
            out[key] = sp.Poly(sp.rem(expr, mod, X), X, domain=sp.QQ)
        den = lcm(*(int(p.clear_denoms()[0]) for p in out.values()))
        require(unit(den), den)
        require(unit(sp.Poly(beta, X, domain=sp.QQ).clear_denoms()[0]), beta)
        yield specialize(
            {
                key: tuple(int(den * x) for x in reversed(p.all_coeffs()))
                for key, p in out.items()
            },
            factor,
        )


def trim(p):
    n = len(p)
    while n and not p[n - 1]:
        n -= 1
    return p[:n]


def split(p):
    """Return primitive factors in ascending coefficient order."""
    p = trim(p)
    require(bool(p), p)
    g = gcd(*p)
    require(unit(g), p)
    if p[-1] < 0:
        g = -g
    return primitive_factors(tuple(x // g for x in p))


@cache
def primitive_factors(p):
    if len(p) == 1:
        return frozenset()
    content, parts = dup_zz_factor(list(reversed(p)), sp.ZZ)
    require(unit(content), p)
    # Multiplicities may be ignored only after checking the product.
    reconstruction = [int(content)]
    for factor, multiplicity in parts:
        for _ in range(multiplicity):
            row = [0] * (len(reconstruction) + len(factor) - 1)
            for i, x in enumerate(reconstruction):
                for j, y in enumerate(reversed(factor)):
                    row[i + j] += x * int(y)
            reconstruction = row
    require(tuple(reconstruction) == p, p)
    return frozenset(tuple(map(int, reversed(f))) for f, _ in parts)


@cache
def resultant_mask(f, g):
    return large(int(dup_resultant(list(reversed(f)), list(reversed(g)), sp.ZZ)))


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def neg(a):
    return tuple(-x for x in a)


def total(rows):
    return tuple(map(sum, zip(*rows, strict=True)))


class Arithmetic:
    """Fixed-size coordinates in a monic quotient or a polynomial ring."""

    def __init__(self, modulus, degree, golden):
        self.modulus = modulus
        self.golden = golden
        # Three rows produce a point, one more a dependence. Two
        # dependences multiply in the pair test.
        self.n = (
            len(modulus) - 1 if modulus else (8 * degree + 1) * (2 if golden else 1)
        )
        self.zero = (0,) * self.n
        self.one = (1,) + (0,) * (self.n - 1)
        self.mul = lru_cache(maxsize=60000)(self._mul)
        self.test = lru_cache(maxsize=60000)(self._test)

    def pad(self, p):
        require(len(p) <= self.n, p)
        return p + (0,) * (self.n - len(p))

    def _mul(self, a, b):
        if a == self.zero or b == self.zero:
            return self.zero
        if a == self.one:
            return b
        if b == self.one:
            return a
        a, b = trim(a), trim(b)
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if self.golden and i % 2 == j % 2 == 1:
                        out[i + j - 2] += x * y
                        out[i + j - 1] += x * y
                    else:
                        out[i + j] += x * y
        if self.modulus:
            while len(out) > self.n:
                v = out.pop()
                for j, w in enumerate(self.modulus[:-1]):
                    out[len(out) - self.n + j] -= v * w
        return self.pad(tuple(trim(out)))

    def _test(self, a):
        if self.modulus:
            # Vanishing at any specialized root requires p to divide
            # this integer resultant, even when the modulus splits mod p.
            if a == self.zero:
                return 0
            return resultant_mask(self.modulus, trim(a))
        if self.golden:
            # Norm of A+B b where b²=b+1. This only enlarges the root set.
            u, v = a[::2], a[1::2]
            out = [0] * len(a)
            for i, x in enumerate(u):
                for j, y in enumerate(v):
                    out[i + j] += x * u[j] + x * y - v[i] * y
            a = tuple(out)
        return split(a)

    def dot(self, row, y):
        return total(self.mul(v, w) for v, w in zip(row, y, strict=True))

    def close(self):
        self.mul.cache_clear()
        self.test.cache_clear()


class Conditions:
    """Intersect disjunctions of required polynomial zeros."""

    def __init__(self, r, d):
        self.r = r
        self.replay = set()
        self.forbidden = set()
        if r.modulus:
            return
        if r.golden:
            # In 240, d[2,4]=-c and d[2,5]=c-1 are nonzero.
            self.forbidden = {(0, 1), (-1, 1)}
            return
        for v in d.values():
            if v != r.zero:
                self.forbidden.update(r.test(v))
        for group in COVERS:
            forms = [total(d[j, i] for i in group) for j in OLD]
            self.forbidden.update(
                frozenset.intersection(*(r.test(v) for v in forms if v != r.zero))
            )

    def possible(self, choices):
        """If only special parameter values work, schedule a full replay there."""
        r = self.r
        if r.modulus:
            mask = 0
            for forms in choices:
                if not forms:
                    return False
                mask = gcd(mask, lcm(*(r.test(v) for v in forms)))
                if mask == 1:
                    return False
            return True
        sets = []
        for forms in choices:
            if not forms:
                return False
            active = frozenset.union(*(r.test(v) for v in forms)) - self.forbidden
            if not active:
                return False
            sets.append(active)
        if not sets:
            return True
        # The parameter must be a root of some f in one selected product.
        # Every other product either contains f or constrains p by resultants.
        for f in min(sets, key=lambda s: (len(s), sum(map(len, s)))):
            mask = 0
            for group in sets:
                if f in group:
                    continue
                mask = gcd(mask, lcm(*(resultant_mask(f, g) for g in group)))
                if mask == 1:
                    break
            require(mask in (0, 1), (f, mask))
            if mask == 0:
                self.replay.add(f)
        return False


def tetrahedra(r, d):
    """Linear forms for dependence coefficients, using frame 2,3,4,5."""
    for j, k in PAIRS:
        rows = []
        for i in OLD:
            if i in (j, k):
                continue
            row = {i: d[j, k], j: d[k, i], k: d[i, j]}
            rows.append(tuple(row.get(u, r.zero) for u in FRAME))
        rows.append((neg(d[j, k]),) * 4)
        planes = tuple(
            tuple(add(x, y) for x, y in zip(a, b, strict=True))
            for a, b in combinations(rows, 2)
        )
        yield (j, k), rows, planes


def exterior_steps():
    columns = [list(combinations(range(4), i)) for i in range(5)]
    return [
        [
            [
                (
                    1 if (k - j) % 2 == 0 else -1,
                    columns[k].index(group[:j] + group[j + 1 :]),
                    i,
                )
                for j, i in enumerate(group)
            ]
            for group in columns[k + 1]
        ]
        for k in range(3)
    ]


STEPS = exterior_steps()


def wedge(r, k, w, row):
    """Append a row to a k-row system represented by its maximal minors."""
    out = []
    for seq in STEPS[k]:
        v = r.zero
        for sign, i, j in seq:
            value = r.mul(row[j], w[i])
            v = add(v, value) if sign > 0 else sub(v, value)
        out.append(v)
    return tuple(out)


def alternatives(z, r):
    """Two zeros would support a dependence on three sites or fewer."""
    if z.count(r.zero) >= 2:
        return None
    forms = [add(a, b) for a, b in combinations(z, 2)]
    return [] if r.zero in forms else [forms]


class Search:
    def __init__(self, r, d):
        self.r = r
        self.d = d
        self.tests = list(tetrahedra(r, d))
        self.conditions = Conditions(r, d)
        self.points = []
        self.stats = Counter()

    def consider(self, w):
        r = self.r
        y = tuple(neg(v) if i % 2 else v for i, v in enumerate(reversed(w)))
        if total(y) == r.zero or y.count(r.zero) > 1:
            return

        def choices():
            for pair, rows, _ in reversed(self.tests):
                z = tuple(r.dot(row, y) for row in rows)
                if self.d[pair] == r.zero:
                    if all(v == r.zero for v in z):
                        yield ()
                        return
                    continue
                forms = alternatives(z, r)
                if forms is None:
                    yield ()
                    return
                yield from forms

        if not self.conditions.possible(choices()):
            return
        for v in self.points:
            if all(
                r.mul(v[i], y[j]) == r.mul(y[i], v[j])
                for i, j in combinations(range(4), 2)
            ):
                return
        self.points.append(y)

    def dead(self, k, w):
        # Check whether a lower-rank intersection lies entirely inside
        # an excluded plane or forces two zero dependence coefficients.
        r = self.r
        for pair, rows, _ in self.tests:
            zeros = sum(all(v == r.zero for v in wedge(r, k, w, row)) for row in rows)
            if zeros >= (5 if self.d[pair] == r.zero else 2):
                return True
        return False

    def visit(self, k, w, start):
        if k == 3:
            self.stats["point_branches"] += 1
            self.consider(w)
            return
        r = self.r
        for u in range(start, len(self.tests)):
            pair, _, planes = self.tests[u]
            if self.d[pair] == r.zero:
                continue
            children = {wedge(r, k, w, row) for row in planes}
            # An identically dependent row already fulfills this test.
            if any(all(v == r.zero for v in h) for h in children):
                continue
            for h in children:
                # Never use a rank increase without excluding every
                # specialization at which all the new minors could vanish.
                if self.conditions.possible((v,) for v in h if v != r.zero):
                    return False
                if self.visit(k + 1, h, u + 1) is False:
                    return False
            return True
        require(self.dead(k, w), ("free intersection", k, w))
        return True

    def graph(self):
        # Represent each old triangle by a containing tetrahedron and
        # eliminate the fourth old point between the two dependences.
        r = self.r
        triples = {}
        values = {}
        for pair, rows, _ in self.tests:
            if self.d[pair] == r.zero:
                continue
            old = [i for i in OLD if i not in pair]
            for j in range(4):
                triples[tuple(old[:j] + old[j + 1 :])] = (pair, j)
            for y in self.points:
                values[pair, y] = tuple(r.dot(row, y) for row in rows)
        require(len(triples) == 20, triples)

        def choices(y, w):
            for pair, i in triples.values():
                v = values[pair, y]
                u = values[pair, w]
                z = [
                    sub(r.mul(v[j], u[i]), r.mul(u[j], v[i]))
                    for j in range(4)
                    if j != i
                ]
                z.extend([r.mul(v[4], u[i]), neg(r.mul(u[4], v[i]))])
                forms = alternatives(z, r)
                if forms is None:
                    yield ()
                    return
                yield from forms

        edges = {
            (y, w)
            for y, w in combinations(self.points, 2)
            if self.conditions.possible(choices(y, w))
        }
        for group in combinations(self.points, 4):
            require(
                any(edge not in edges for edge in combinations(group, 2)),
                ("four-clique", group),
            )
        self.stats["vertices"] += len(self.points)
        self.stats["edges"] += len(edges)


def run(data, stats, modulus=(), golden=False):
    degree = max(map(len, data.values())) - 1
    r = Arithmetic(modulus, degree, golden)
    d = {k: r.pad(v) for k, v in data.items()}
    try:
        require(d[0, 1] != r.zero, d)
        for i, j, k, h in combinations(OLD, 4):
            v = r.mul(d[i, j], d[k, h])
            w = r.mul(d[i, k], d[j, h])
            z = r.mul(d[i, h], d[j, k])
            require(add(v, z) == w, d)
        if any(
            all(total(d[j, i] for i in group) == r.zero for j in OLD)
            for group in COVERS
        ):
            stats["covered"] += 1
            return set()
        search = Search(r, d)
        if not search.visit(0, (r.one,), 0):
            # A different ordering avoids exceptional pivots. Restart the
            # entire rank calculation, discarding the first search tree.
            require(bool(modulus), data)
            stats["reordered"] += 1
            search = Search(r, d)
            search.tests[1:] = reversed(search.tests[1:])
            require(search.visit(0, (r.one,), 0), data)
        search.graph()
        stats.update(search.stats)
        return search.conditions.replay
    finally:
        r.close()


def solve(index, sy, d, basis):
    stats = Counter()
    if index in CURVES:
        data = curve_minors(index, sy, d, basis)
        golden = index == 240
        require(all(any(data[k]) == (v != 0) for k, v in d.items()), index)
        exceptional = run(data, stats, golden=golden)
        stats["curves"] += 1
        stats["exceptional_factors"] += len(exceptional)
        for factor in sorted(exceptional):
            replays = (
                golden_specializations(data, factor)
                if golden
                else [specialize(data, factor)]
            )
            for modulus, rows in replays:
                run(rows, stats, modulus)
                stats["replays"] += 1
    else:
        stats["isolated_seeds"] += 1
        for modulus, rows in isolated_minors(sy, d, basis):
            run(rows, stats, modulus)
            stats["isolated_factors"] += 1
    primitive_factors.cache_clear()
    resultant_mask.cache_clear()
    return stats


def main():
    records = []
    totals = Counter()
    for index, sy, d, basis in seeds():
        stats = solve(index, sy, d, basis)
        records.append({"index": index, **stats})
        totals.update(stats)
    require(len(records) == 90 and totals["curves"] == 9, totals)
    return {"prime_strictly_above": LIMIT, "totals": dict(totals), "records": records}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
