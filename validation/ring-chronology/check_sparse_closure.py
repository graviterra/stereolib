"""Independent rank and scalar tests of the dense and sparse constructions."""

import json
import sys
from collections import Counter
from functools import reduce
from itertools import combinations, product
from operator import xor
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from contact_codes import bits, transpose
from extended_ring_closure import hamming_extension
from label_completion import complete, indices, short_basis
from sparse_ring_closure import (
    allocation,
    compile_checks,
    compile_table,
    flag_order,
    virtual_closure,
    walk_checks,
    witness,
)


def rank(vectors):
    # Low-pivot elimination, independent of the compiler's high-pivot order.
    pivots = {}
    for v in vectors:
        while v:
            b = v & -v
            if b not in pivots:
                pivots[b] = v
                break
            v ^= pivots[b]
    return len(pivots)


def triples(points):
    return rank(
        (1 << a) | (1 << b) | (1 << (a ^ b))
        for a, b in combinations(sorted(points), 2)
        if b < a ^ b and a ^ b in points
    )


def bound(k, excess):
    m = k - (max(1, excess) - 1).bit_length()
    return m, max(0, m - 2) if k > 3 or excess else 0


def verify(points, k):
    s = set(points)
    e = len(s) - (1 << (k - 1))
    m, limit = bound(k, e)
    defect = len(s) - 1 - k - triples(s)
    added = complete(s, k)
    assert len(added) <= limit and rank(added) == len(added) and s.isdisjoint(added)
    t = s.union(added)
    assert triples(t) == len(t) - 1 - k
    assert len(short_basis(sorted(s - {0}), 3)) == len(s) - 1 - k - defect
    if e:
        cap = (1 << (m - 1)) - m
        assert 0 <= defect <= cap
        if m >= 3 and k <= 5:
            contained = any(
                rank(x for x in s if not (x & a).bit_count() % 2) <= k - m
                for a in range(1, 1 << k)
            )
            assert contained == (defect == cap)
    return defect, len(added)


def exhaust():
    counts = Counter()
    for k in range(1, 5):
        for n in range((1 << (k - 1)) - 1, 1 << k):
            for pts in combinations(range(1, 1 << k), n):
                if rank(pts) != k:
                    continue
                verify({0, *pts}, k)
                counts["exact_half" if n + 1 == 1 << (k - 1) else "above_half"] += 1
    return dict(counts)


def extremal():
    hits = 0
    for k in range(3, 9):
        odd = set(range(1, 1 << k, 2))
        for e in range((1 << (k - 3)) + 1):
            m, limit = bound(k, e)
            s = odd | set(range(0, e << m, 1 << m)) if e else (odd - {1}) | {0}
            delta, cost = verify(s, k)
            if e:
                assert delta == (1 << (m - 1)) - m
            assert cost == limit
            hits += 1
        for m in range(3, k + 1):
            labs = [x for x in range(1, 1 << k) if x & 1 or x % (1 << m) == 0] + [
                1,
                0,
                1,
            ]
            order = flag_order(labs)
            checks = walk_checks(labs, order)
            assert len(checks) == rank(checks) == len(labs) - k
            assert max(h.bit_count() for h in transpose(checks, len(labs))) <= 4
            assert all(
                not reduce(xor, (labs[i] for i in indices(row))) for row in checks
            )
    return hits


def scalar(result):
    """Enumerate all sign choices by splitting at the middle site."""
    coeffs = result["coefficients"]
    mid = len(coeffs) // 2

    def halves(rows):
        sums = {0: {""}}
        for a, b in rows:
            nxt = {}
            for s, t in product((-1, 1), repeat=2):
                c = "Z" if s == t else "E"
                for total, words in sums.items():
                    nxt.setdefault(total + a * s + b * t, set()).update(
                        w + c for w in words
                    )
            sums = nxt
        return sums

    left, right = halves(coeffs[:mid]), halves(coeffs[mid:])
    return {
        u + v for z, words in left.items() for u in words for v in right.get(-z, ())
    }


def word(labels, offset, u):
    return "".join(
        "ZE"[((x & u).bit_count() ^ (offset >> i)) & 1] for i, x in enumerate(labels)
    )


def check_lift(result, w):
    pairs = witness(result, w)
    assert all(abs(a) == abs(b) == 1 for a, b in pairs)
    assert "".join("ZE"[a != b] for a, b in pairs) == w
    assert (
        sum(
            a * s + b * t
            for (a, b), (s, t) in zip(result["coefficients"], pairs, strict=True)
        )
        == 0
    )


def randomized():
    rng = Random(89440)
    total = 0
    trials = 0
    nested = 0
    for k in range(4, 9):
        for j in range(40):
            target = (1 << (k - 1)) + j % 5
            if j % 2:
                pts = set(rng.sample(range(1, 1 << k), target - 1))
            else:
                pts = set(range(1, 1 << k, 2))
                pts.difference_update(rng.sample(sorted(pts), 4))
                pts.update(rng.sample(range(2, 1 << k, 2), target - 1 - len(pts)))
            if rank(pts) != k:
                continue
            verify(pts | {0}, k)
            labels = sorted(pts) + [0, min(pts)]
            rng.shuffle(labels)
            offset = rng.randrange(1 << len(labels))
            result = virtual_closure(labels, offset)
            assert (
                len(result["coefficients"]) == len(labels) and result["forced_Z"] == 0
            )
            for i, row in enumerate(result["equations"][: len(result["added"])]):
                nested += any(len(labels) <= x < len(labels) + i for x in row["ends"])
            for u in range(1 << k):
                check_lift(result, word(labels, offset, u))
                total += 1
            trials += 1
    return {"trials": trials, "witnesses": total, "nested_definitions": nested}


def small():
    rng = Random(234)
    total = 0
    for n in (7, 8):
        for i in range(36):
            labs = rng.sample(range(1, 16), n)
            if rank(labs) != 4:
                continue
            offset = rng.randrange(1 << n)
            result = virtual_closure(labs, offset)
            assert scalar(result) == {word(labs, offset, u) for u in range(16)}
            total += 1
    for n in range(2, 10):
        for i in range(24):
            d = rng.randrange(n + 1)
            rows = [(1 << j) | (rng.randrange(1 << (n - d)) << d) for j in range(d)]
            syndrome = rng.randrange(1 << d)
            result = compile_checks(
                {"columns": list(transpose(rows, n)), "rows": d, "syndrome": syndrome}
            )
            wanted = {
                "".join("ZE"[int(c)] for c in bits(w, n))
                for w in range(1 << n)
                if all(
                    ((w & h).bit_count() ^ (syndrome >> j)) % 2 == 0
                    for j, h in enumerate(rows)
                )
            }
            assert not result["forced_Z"] and scalar(result) == wanted
            if result["method"] in ("virtual", "private"):
                for w in wanted:
                    check_lift(result, w)
            total += 1
    return total


def edges():
    def rejects(f, *args, **kwargs):
        try:
            f(*args, **kwargs)
        except ValueError:
            return
        raise AssertionError((f, args))

    rejects(compile_table, {"generators": ["10z"], "offset": "000"})
    rejects(compile_checks, {"columns": [1, 1], "rows": 2})
    rejects(compile_checks, {"columns": [1, 1], "rows": 1, "syndrome": 2})
    rejects(compile_checks, {"columns": [1, 0], "rows": 1}, max_sites=1)
    rejects(complete, {0, 1, 2, 3}, 3)
    rejects(short_basis, [1, 2, 3], prefix=[1])
    rejects(list, indices(-1))
    assert walk_checks([1, 3, 2, 0], iter(range(4))) == (7, 15)
    assert short_basis(iter([1, 2, 3])) == (7,)
    rejects(allocation, [8], 3)
    rejects(walk_checks, [1, 2, 3], [0, 1, 2, 2])
    rejects(virtual_closure, [1, 2, 4], added=[3, 5, 6])
    assert complete({0, 1, 2, 4}, 3) == []
    assert allocation([15, 15, 15], 7) is None
    assert (
        compile_checks({"columns": hamming_extension(6), "rows": 7})["method"]
        == "extended"
    )
    # A second definition needs the first virtual endpoint.
    labels = [1, 2, 4, 8, 3, 5, 6]
    v = virtual_closure(labels, 1, [9, 15])
    assert scalar(v) == {word(labels, 1, u) for u in range(16)}
    for u in range(16):
        check_lift(v, word(labels, 1, u))
    rejects(witness, v, "ZZZZZZZ")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    edges()
    print(
        json.dumps(
            {
                "all_spanning_sets_through_rank_four": exhaust(),
                "sharp_cardinalities": extremal(),
                "random": randomized(),
                "complete_sign_supports": small(),
            },
            indent=2,
        )
    )
