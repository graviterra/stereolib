"""Exclude opposite phases in the reduced six-bit affine-half problem.

See phasecover-finite.tex for the reduction. Only necessary conditions are
used. A complete tiling surviving these tests is a hard failure, even under
python -O. The module check_ring_half_four supplies exact rational elimination.
"""

import json
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, permutations, product

from check_ring_half_four import extend, signature


def powers(s):
    t = s
    while True:
        yield t
        if t == 0:
            return
        t = (t - 1) & s


def bits(s):
    return [i for i in range(s.bit_length()) if s >> i & 1]


def parity(s, r):
    return ((s & ~r).bit_count() & 1) + 2 * ((s & r).bit_count() & 1)


V = 31
W = 47


def diff(s, r):
    return s & (r ^ (3 if parity(s, r) == 2 else (s ^ 3)))


def shapes():
    """Bits 0..5 are x,y,u,v,a,b. Bits 6,7 are fresh positions.

    The first five right masks cover all sides up to reflection and swaps
    within each shared pair. Each witness direction deletes one F bit and
    adds at most one position. Only u,v can be exchanged.
    """
    for r in (34, 43, 26, 19, 31):
        a = diff(V, r)
        for swaps in product(*[(0, 32 if a >> i & 1 else 16, 64, 128) for i in (2, 3)]):
            if 128 in swaps and (64 not in swaps or swaps[0] != 64):
                continue
            m = max(6, max(swaps).bit_length())
            for ext in range(1 << (m - 6)):
                right = r | (ext << 6)
                labels = {V, W}
                need = {V, W}
                for i, t in enumerate((0, 0) + swaps):
                    d = (1 << i) ^ t
                    labels |= {s ^ d for s in labels}
                    if t:
                        need.add((V if a >> i & 1 else W) ^ d)
                tops = {
                    s
                    for s in labels
                    if s & 3 == 3 and s.bit_count() == 5 and parity(s, right) in (1, 2)
                }
                if not need <= tops:
                    continue
                for k in range(len(tops - need) + 1):
                    for other in combinations(sorted(tops - need), k):
                        peaks = tuple(sorted(need | set(other)))
                        if any(
                            (s & t).bit_count() != 4
                            for s, t in combinations(peaks, 2)
                            if parity(s, right) != parity(t, right)
                        ):
                            continue
                        allowed = tuple(
                            sorted(
                                s
                                for s in labels
                                if s.bit_count() >= 2 and any(s & t == s for t in peaks)
                            )
                        )
                        if any(
                            not any(
                                z & (s ^ (1 << i)) == (s ^ (1 << i)) and not z >> i & 1
                                for z in allowed
                            )
                            for s in peaks
                            for i in bits(diff(s, right))
                        ):
                            continue
                        yield m, right, peaks, allowed


def forms(r, peaks):
    """Negative signs in the Y and Z representations after column flips."""

    def go(neg, seen):
        if len(neg) == len(peaks):
            yield neg
            return
        s = peaks[len(neg)]
        for p in powers(s & seen & ~3):
            ok = True
            for t, q in zip(peaks, neg):
                if parity(s, r) != parity(t, r) and ((p ^ q) & s & t).bit_count() != 1:
                    ok = False
            if ok:
                yield from go(neg + (p,), seen | s)

    yield from go((), 0)


def search_cover(vertex_count, missing, rows, prefix, cube, good, base, counts):
    """Branch on the uncovered vertex with the fewest compatible cells."""
    # A bit of missing denotes a vertex, a bit of live a candidate cell.
    candidates = []
    bypoint = [0] * vertex_count
    for s, n, row in rows:
        d = cube(s, n ^ prefix[s])
        if d & missing != d:
            continue
        r = 1 << len(candidates)
        candidates.append((d, row))
        while d:
            j = d & -d
            bypoint[j.bit_length() - 1] |= r
            d ^= j
    banned = []
    for d, _ in candidates:
        h = 0
        while d:
            j = d & -d
            h |= bypoint[j.bit_length() - 1]
            d ^= j
        banned.append(h)

    def rec(missing, live, basis):
        counts["nodes"] += 1

        if not missing:
            raise ArithmeticError("unexcluded exact cover", basis)
        search = missing
        opts = live
        while search:
            j = search & -search
            r = bypoint[j.bit_length() - 1] & live
            if not r:
                return
            if r.bit_count() < opts.bit_count():
                opts = r
            search ^= j
        while opts:
            j = opts & -opts
            i = j.bit_length() - 1
            opts ^= j
            d, row = candidates[i]
            new = extend(basis, row)
            if good(new):
                rec(missing ^ d, live & ~banned[i], new)

    rec(missing, (1 << len(candidates)) - 1, base)


def solve(m, right, peaks, allowed):
    M = 1 << m

    def terms(s, n=0):
        return tuple(
            0 if not (s >> i & 1) else -1 if n >> i & 1 else 1 for i in range(m)
        )

    c = Counter()

    # Reject only identities forced on every point of the null space.
    @lru_cache(40000)
    def good(bas):
        w = signature(bas, m)
        x, y, z = w[m:]
        if (
            len(set(map(abs, w[:m]))) < m
            or 0 in w[:m]
            or not x
            or len(set(map(abs, [x, y, z]))) < 3
        ):
            return False
        ts = {abs(i + j) for i in (x, y) for j in (x, z, -x, -z)}
        return all(abs(i) not in ts for i in w[:m])

    @cache
    def cube(s, n):
        return sum(1 << i for i in range(M) if i & s == n)

    for ns in forms(right, peaks):
        c["forms"] += 1
        bas = extend((), terms(3) + (-1, 0, 0))
        # Fix X=x+y. For beta=+ the Y and Z blocks enter negated.
        init = []
        for s, n in zip(peaks, ns):
            left = parity(s, right) == 2
            bas = extend(bas, terms(s ^ 3, n) + ((0, -1, 0) if left else (0, 0, -1)))
            prescribed = n ^ (s ^ 3 if left else s)
            init.extend([(s, prescribed), (s, prescribed ^ diff(s, right))])
        if not good(bas):
            continue
        c["valid"] += 1
        rows = []
        for s in sorted(set(allowed) - set(peaks)):
            if s.bit_count() < 2:
                continue
            p = parity(s, right)
            for n in powers(s):
                for beta in (1, -1):
                    if p == 3 and beta == 1 and s.bit_count() == 2:
                        continue
                    row = terms(s, n) + (
                        (p & 1) - beta * (p >> 1),
                        1 - (p & 1),
                        beta * (1 - (p >> 1)),
                    )
                    if good(extend(bas, row)):
                        rows.append((s, n if beta > 0 else n ^ (right & s), row))
        for left_order in permutations(bits((M - 1) ^ right)):
            for right_order in permutations(bits(right)):
                c["orders"] += 1
                pref = [0] * m
                for order in [left_order, right_order]:
                    mask = 0
                    for i in order:
                        pref[i] = mask
                        mask |= 1 << i
                pr = {
                    s: sum(1 << i for i in bits(s) if (pref[i] & s).bit_count() % 2)
                    for s in allowed
                }
                missing = (1 << M) - 1

                for s, n in init:
                    block = cube(s, n ^ pr[s])
                    if block & missing != block:
                        break
                    missing ^= block
                else:
                    c["legal"] += 1
                    search_cover(M, missing, rows, pr, cube, good, bas, c)

    good.cache_clear()
    cube.cache_clear()
    return c


def main():
    report = {}
    for m, r, peaks, allowed in sorted(set(shapes())):
        counts = report.setdefault(m, Counter())
        counts["families"] += 1
        counts.update(solve(m, r, peaks, allowed))
    if set(report) != {6, 7, 8} or any(c["nodes"] == 0 for c in report.values()):
        raise ArithmeticError("incomplete search")
    print(json.dumps(report, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
