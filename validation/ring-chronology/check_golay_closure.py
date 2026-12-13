"""Check the two Golay signed closures using only integer arithmetic.

Reconstruct the expected words from the cyclic generator and the parity
extension. Independently check the support, row space, radix bounds and
every accepted signing. Translation is a local identity at each site.
No molecular coordinates or physical interpretation enter these checks.
"""

import json
import sys
from collections import Counter
from itertools import permutations, product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from golay_ring_closure import build, lift, lift_with_trials


def span(rows):
    out = {0}
    for row in rows:
        out.update({x ^ row for x in out})
    return out


def words(n):
    g = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
    # Polynomial division over F2.
    r = (1 << 23) | 1
    while r.bit_length() >= g.bit_length():
        r ^= g << (r.bit_length() - g.bit_length())
    assert r == 0
    gens = [g << i for i in range(12)]
    want = {0: 1, 7: 253, 8: 506, 11: 1288, 12: 1288, 15: 506, 16: 253, 23: 1}
    if n == 24:
        gens = [v | ((v.bit_count() % 2) << 23) for v in gens]
        want = {0: 1, 8: 759, 12: 2576, 16: 759, 24: 1}
    code = span(gens)
    assert len(code) == 4096 and Counter(map(int.bit_count, code)) == want
    if n == 23:
        assert sum(comb(n, t) for t in range(4)) * len(code) == 1 << n
    return gens, code, want


def check_vectors(n, pairs, coeffs, gens, code):
    # Convert the emitted sparse options to dense integer vectors. The
    # first twelve rows are on vertices. The final row is independent.
    m = 12 + int(n == 24)
    rows = [0] * m
    baseline = [0] * m
    dense = []
    assert len(pairs) == len(coeffs) == n
    for i, (pair, (a, b)) in enumerate(zip(pairs, coeffs, strict=True)):
        z, e = pair
        columns = []
        for bit, option in enumerate((z, e)):
            col = [0] * m
            for j, t in option:
                assert 0 <= j < m and not col[j] and t in (-1, 1)
                col[j] = t
            assert sum(col[:12]) == 0
            assert sum(map(abs, col[:12])) == (4 if i == 0 else 2 if i < 23 else 0)
            # The score of vertex 11 is zero. Its balance follows by summing.
            digits = col[:11] + col[12:]
            assert a + (-b if bit else b) == 2 * sum(
                x * 9**j for j, x in enumerate(digits)
            )
            columns.append(col)
        for j, (x, y) in enumerate(zip(*columns, strict=True)):
            assert not (x and y)
            if x or y:
                rows[j] |= 1 << i
            baseline[j] += x
        dense.append(columns)
    # A sum of selected signed digits lies in [-8,8] in each row. At the
    # lowest nonzero digit it cannot vanish mod 9. Thus scalar closure forces
    # all row sums to vanish. Mod 2 the signs disappear.
    assert all(v.bit_count() == 8 for v in rows)
    assert all(x % 2 == 0 for x in baseline)
    dual = span(rows)
    assert len(dual) == 1 << (n - 12)
    assert all((h & v).bit_count() % 2 == 0 for h in rows for v in gens)
    if n == 24:
        assert dual == code and rows[12] >> 23 == 1
        assert rows[12] ^ (1 << 23) in words(23)[1]
    else:
        assert dual == {v for v in code if v.bit_count() % 2 == 0}
    assert min(h.bit_count() for h in dual if h) == 8
    # For any independent check basis its XOR is a nonzero dual word.
    # At least eight odd columns mean at most 4n-8 ones at load <=4.
    assert 8 * (n - 12) > 4 * n - 8
    return rows, dense, Counter(map(int.bit_count, dual))


def component(chosen):
    terminals = {j for j in range(12) if chosen[0][j]}
    edges = [{j for j in range(12) if col[j]} for col in chosen[1:23]]
    reached = {min(terminals)}
    while True:
        expanded = reached.union(*(e for e in edges if reached & e))
        if expanded == reached:
            break
        reached = expanded
    assert terminals <= reached
    return len(reached)


def letters(v, n):
    return "".join("ZE"[v >> j & 1] for j in range(n))


def replay(v, coeffs, signs):
    assert len(signs) == len(coeffs)
    total = 0
    for j, ((a, b), (r, t)) in enumerate(zip(coeffs, signs, strict=True)):
        assert r in (-1, 1) and t in (-1, 1)
        assert (r != t) == bool(v >> j & 1)
        total += a * r + b * t
    assert total == 0


def shifted(n, pairs, coeffs, rows):
    # At each site bit flip, (a,b)->(a,-b), (r,t)->(r,-t). The integer
    # sum is unchanged and the E indicator toggles. These involutions commute.
    for i in range(n):
        opts, changed = build(n, 1 << i)
        assert opts == [p[::-1] if i == j else p for j, p in enumerate(pairs)]
        assert changed == [(a, -b if i == j else b) for j, (a, b) in enumerate(coeffs)]
        a, b = coeffs[i]
        c, d = changed[i]
        for r, t in product((-1, 1), repeat=2):
            assert a * r + b * t == c * r - d * t and (r != t) != (r != -t)
    # The first twelve coordinates form an information set. Independently
    # verify one representative per coset by counting distinct syndromes.
    syndromes = set()
    for k in range(1 << (n - 12)):
        offset = k << 12
        syndromes.add(tuple((row & offset).bit_count() % 2 for row in rows))
        _, translated = build(n, offset)
        replay(offset, translated, lift(letters(offset, n), offset))
        try:
            lift(letters(offset ^ 1, n), offset)
        except ValueError:
            pass
        else:
            raise AssertionError("single-site error accepted")
    assert len(syndromes) == 1 << (n - 12)
    return len(syndromes)


def frame_proof(n, gens):
    """Finite normalization certificate for all permutations of the input."""
    from contact_codes import basis
    from golay_ring_closure import frame, heptads, reorder, site_map

    if n == 24:
        # Any site can serve as parity. Moving the puncture to position
        # 23 gives a permutation of the standard parity extension.
        for i in range(24):
            order = [j for j in range(24) if j != i] + [i]
            rows = reorder(gens, order)
            mapping = site_map(24, rows)
            assert mapping is not None and reorder(gens, mapping) == rows
        return {"punctures": 24}
    blocks = heptads(gens)
    assert len(blocks) == 253
    ref = None
    count = 0
    for h in blocks:
        seven = [i for i in range(23) if h >> i & 1]
        for anchor in range(23):
            if h >> anchor & 1:
                continue
            order = frame(blocks, seven, anchor)
            assert order and sorted(order) == list(range(n))
            normal = reorder(gens, order)
            if ref is None:
                ref = normal
            assert normal == ref
            count += 1
            outside = anchor
    # The sorted frame for any heptad and outside point has identical
    # row space. Thus it suffices to exhaust orderings on a single frame.
    good = set()
    for permutation in permutations(seven):
        order = frame(blocks, permutation, outside)
        assert order and sorted(order) == list(range(n))
        if reorder(gens, order) == ref:
            good.add(permutation)
    assert count == 4048 and len(good) == 2520
    assert all((p[1], p[0], *p[2:]) not in good for p in good)
    assert site_map(n, basis(gens)) == tuple(range(n))
    return {"frames": count, "orderings": 5040, "first_order_successes": len(good)}


def verify(n):
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    gens, code, weights = words(n)
    pairs, coeffs = build(n)
    rows, dense, dual = check_vectors(n, pairs, coeffs, gens, code)
    sizes = Counter()
    trials = Counter()
    for v in code:
        signs, count = lift_with_trials(letters(v, n))
        replay(v, coeffs, signs)
        chosen = [alternatives[(v >> i) & 1] for i, alternatives in enumerate(dense)]
        for entries in zip(*chosen, strict=True):
            assert sum(t * r for t, (r, _) in zip(entries, signs, strict=True)) == 0
        sizes[component(chosen)] += 1
        trials[count] += 1
    assert sizes == {10: 6, 11: 376, 12: 3714}
    assert max(trials) <= (1 if n == 23 else comb(7, 3))
    cosets = shifted(n, pairs, coeffs, rows)
    return {
        "sites": n,
        "normalization": frame_proof(n, gens),
        "dimension": 12,
        "minimum_distance": min(w for w in weights if w),
        "weights": weights,
        "dual_weights": dict(sorted(dual.items())),
        "support_rows": rows,
        "max_abs_coefficient": max(abs(x) for row in coeffs for x in row),
        "component_sizes": dict(sorted(sizes.items())),
        "orientation_trials": dict(sorted(trials.items())),
        "scalar_replays": len(code),
        "coset_representatives": cosets,
    }


if __name__ == "__main__":
    print(json.dumps({n: verify(n) for n in (23, 24)}, indent=2))
