"""Certify necessary Gale minor equations for uncovered six-site sets.

Assumes p > 419, no collinear triple, every five spanning with a pair of
opposite dependence coefficients, and no two-level cover of the six.
Exposes seeds() for check_ring_uncovered_extensions.py. Gröbner bases are
proposals. The actual checks use linear algebra and polynomial identities
over Z with primes through 419 inverted.
"""

import json
from collections import Counter, defaultdict
from functools import cache
from itertools import (
    combinations as comb,
)
from itertools import (
    combinations_with_replacement,
)
from itertools import (
    permutations as perm,
)
from math import gcd

import sympy as s
from check_ring_stable_quintuples import LIMIT, large, require


@cache
def unit(x):
    return large(int(x)) == 1


n = 6
vs = range(n)
opts = [[e for e in comb(vs, 2) if i not in e] for i in vs]


def reps():
    # Relabel the pair selected at 5 to (0,1), leaving 10**5 words.
    # Each table in revs is one permutation with the indicated preimage.
    facts = [1, 10, 100, 1000, 10000, 100000]
    revs = defaultdict(list)
    for g in perm(vs):
        m = [
            {
                (i, j): opts[g[k]].index(tuple(sorted((g[i], g[j])))) * facts[g[k]]
                for i, j in opts[k]
            }
            for k in vs
        ]
        revs[g.index(5), tuple(sorted((g.index(0), g.index(1))))].append(m)
    seen = set()
    for r in range(10**5):
        if r in seen:
            continue
        e = tuple(opts[i][r // facts[i] % 10] for i in vs)
        for i, pair in enumerate(e):
            for m in revs[i, pair]:
                seen.add(sum(q[x] for q, x in zip(m, e)))
        yield e
    require(len(seen) == 10**5, len(seen))


pairs = list(comb(range(n - 1), 2))
D = {}
for i, j in comb(vs, 2):
    if j == 5:
        continue
    D[i, j] = tuple(int(t == (i, j)) for t in pairs)
    D[j, i] = tuple(-a for a in D[i, j])
for i in vs:
    D[i, i] = (0,) * 10
for i in range(n - 1):
    D[i, 5] = tuple(-sum(c) for c in zip(*(D[i, j] for j in range(n - 1))))
    D[5, i] = tuple(-a for a in D[i, 5])


def add(*v):
    return tuple(map(sum, zip(*v)))


def div(v):
    q = gcd(*v)
    if not q:
        return v
    require(unit(q), q)
    return tuple(a // q for a in v)


def red(v, basis):
    for j, w in basis.items():
        if v[j]:
            v = div(tuple(x * w[j] - y * v[j] for x, y in zip(v, w)))
    return v


def elim(rows):
    basis = {}
    for v in rows:
        v = red(v, basis)
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            require(unit(v[j]), v)
            basis[j] = v
    return basis


covers = [[add(*(D[j, i] for i in I)) for j in vs] for r in (2, 3) for I in comb(vs, r)]


def analyze(e):
    t = [{i, *s} for i, s in enumerate(e)]
    z = {(i, j) for i, j in comb(vs, 2) if e[i] == e[j]}
    if any(
        (t[i] == t[j] or (not (t[i] & t[j]) and (i, j) not in z))
        for i, j in comb(vs, 2)
    ):
        return "ineligible"
    eqs = [add(D[i, j], D[i, k]) for i, (j, k) in enumerate(e)] + [
        D[i, j] for i, j in z
    ]
    basis = elim(eqs)
    if any(all(not any(red(v, basis)) for v in C) for C in covers):
        return "covered"
    D1 = {k: red(v, basis) for k, v in D.items()}
    zeros = {(i, j) for i, j in comb(vs, 2) if not any(D1[i, j])}
    if any(sum(i in p for p in zeros) >= 2 for i in vs):
        return "collinear"
    require(z <= zeros, e)
    if z != zeros:
        return "more"
    return len(basis), len(zeros)


def equations(e):
    z = {(i, j) for i, j in comb(vs, 2) if e[i] == e[j]}
    eqs = [add(D[i, j], D[i, k]) for i, (j, k) in enumerate(e)] + [
        D[i, j] for i, j in z
    ]
    base = next((i, j) for i, j in comb(vs, 2) if (i, j) not in z)
    ext = eqs + [D[base]]
    M = s.Matrix(ext).row_join(s.Matrix([0] * len(eqs) + [1]))
    rref, piv = M.rref()
    # The linear parametrization must contain every modular solution.
    # A square pivot minor remains nonsingular. Verify the substitution
    # with the remaining variables free, so there are no hidden constraints.
    require(10 not in piv, e)
    rows = M.T.rref()[1]
    require(unit(M.extract(rows, piv).det()), e)
    sy = s.symbols("a b c d e")
    it = iter(sy)
    x = [0 if i in piv else next(it) for i in range(10)]
    for r, j in enumerate(piv):
        x[j] = rref[r, -1] - sum(rref[r, i] * v for i, v in enumerate(x))
    sy = sy[: 10 - len(piv)]
    require(all(unit(s.Poly(w, *sy).clear_denoms()[0]) for w in x), e)
    require(all(s.expand(v) == 0 for v in M * s.Matrix([*x, -1])), e)
    d = {(i, j): sum(a * b for a, b in zip(x, c)) for (i, j), c in D.items()}
    poly = [
        s.expand(d[i, j] * d[k, l] - d[i, k] * d[j, l] + d[i, l] * d[j, k])
        for i, j, k, l in comb(range(5), 4)
    ]
    nz = [d[i, j] for i, j in comb(vs, 2) if (i, j) not in z]
    for i, (j, k) in enumerate(e):
        for r in vs:
            if (min(i, r), max(i, r)) not in z and i != r:
                break
        nz.extend([s.expand(d[r, j] + d[r, k]), s.expand(d[r, j] + d[r, k] + d[r, i])])
    return (
        sy,
        d,
        poly,
        tuple(dict.fromkeys([a for a in nz if s.sympify(a).free_symbols])),
    )


def basic(poly, sy, targets):
    # Check the proposed first basis in spans of monomial multiples.
    # Row reduction scales the reduced row only by units.
    def tdict(f):
        p = s.Poly(f, *sy, domain=s.QQ)
        den, p = p.clear_denoms()
        require(unit(den), den)
        return {m: int(c) for m, c in p.terms() if c}

    def red(v):
        while v:
            m = max(v)
            if m not in basis:
                break
            b = basis[m]
            g = gcd(v[m], b[m])
            u, w = b[m] // g, v[m] // g
            require(unit(u), u)
            if u != 1:
                v = {k: u * x for k, x in v.items()}
            for k, x in b.items():
                if r := v.get(k, 0) - w * x:
                    v[k] = r
                elif k in v:
                    del v[k]
        return v

    basis = {}
    p = list(map(tdict, poly))
    tt = list(map(tdict, targets))
    for lim in range(2, 9):
        for m in combinations_with_replacement(range(len(sy)), lim - 2):
            z = tuple(m.count(i) for i in range(len(sy)))
            for row in p:
                u = red({tuple(x + y for x, y in zip(z, k)): c for k, c in row.items()})
                if u:
                    g = gcd(*u.values())
                    if unit(g):
                        u = {k: x // g for k, x in u.items()}
                    basis[max(u)] = u
        if all(not red(dict(v)) for v in tt):
            return lim
    raise RuntimeError((poly, targets))


def solve(poly, sy, nz):
    t = s.Symbol("t")
    g = list(s.groebner(poly, *sy, domain=s.QQ, order="lex"))
    deg = basic(poly, sy, g)
    rounds = 0
    # Every new equation w must follow by multiplication by a power
    # of h followed by additions of polynomial multiples of the previous
    # equations. We retain the quotients and check each identity.
    for h in nz:
        r = s.groebner(g + [1 - t * h], t, *sy, domain=s.QQ, order="lex")
        hnew = [q for q in r if not q.has(t)]
        if hnew == g:
            continue
        for w in hnew:
            z = w
            for k in range(12):
                prev = z
                qs, z = s.reduced(z, g, *sy, domain=s.QQ)
                require(
                    all(unit(s.Poly(q, *sy).clear_denoms()[0]) for q in [*qs, z, w]),
                    (w, h),
                )
                require(
                    s.expand(prev - z - sum(x * y for x, y in zip(qs, g, strict=True)))
                    == 0,
                    (w, h),
                )
                if z == 0:
                    break
                z *= h
            else:
                raise RuntimeError("sat")
            rounds = max(rounds, k)
        g = hnew
        if g == [1]:
            break
    return deg, rounds, g


def seeds(stats=None):
    if stats is None:
        stats = Counter()
    for i, e in enumerate(reps()):
        stats["patterns"] += 1
        kind = analyze(e)
        if isinstance(kind, str):
            stats[kind] += 1
            continue
        stats["linear_survivors"] += 1
        sy, d, poly, nz = equations(e)
        deg, rounds, g = solve(poly, sy, nz)
        stats["maximum_degree"] = max(stats["maximum_degree"], deg)
        stats["maximum_power"] = max(stats["maximum_power"], rounds)
        if g == [1]:
            stats["inconsistent"] += 1
        else:
            yield i, sy, d, g


def main():
    stats = Counter()
    records = []
    for i, sy, _d, g in seeds(stats):
        finite = bool(s.groebner(g, *sy, domain=s.QQ).is_zero_dimensional)
        stats["finite" if finite else "curves"] += 1
        records.append({"index": i, "basis": list(map(str, g)), "finite": finite})
    require(
        (stats["patterns"], stats["linear_survivors"], len(records)) == (1499, 143, 90),
        stats,
    )
    return {"prime_strictly_above": LIMIT, "totals": dict(stats), "records": records}


if __name__ == "__main__":
    print(json.dumps(main(), sort_keys=True, indent=2))
