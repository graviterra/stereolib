"""Finite checks for ternary coverage thresholds and signing multiplicity.

No sampling. All inequalities use integers or rational powers, including
comparisons of the logarithmic thresholds. Decimals are for display only.
"""

import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, log2, prod


def rank(rows):
    pivots = {}
    for x in rows:
        while x:
            i = x.bit_length()
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return len(pivots)


def parity(mask):
    return mask.bit_count() % 2


def linear(form, d):
    """Truth table of a binary linear form, low bit at input zero."""
    return sum(parity(form & x) << x for x in range(1 << d))


def triple_costs():
    # Check the carry identity for all lifts of three entries modulo four.
    for entries in product(range(4), repeat=3):
        sums = [
            sum(x for x, use in zip(entries, u) if use)
            for u in product(range(2), repeat=3)
        ]
        assert sum(x // 2 for x in sums if x % 2 == 0) % 2 == prod(entries) % 2

    # All four c's in (T1) have arbitrary parts on the original three bits.
    forms = [linear(i, 3) for i in range(8)]
    x, y, z = (forms[i] for i in (1, 2, 4))
    residuals = {
        (x & y & z) ^ a ^ (x & b) ^ (y & c) ^ (z & d)
        for a, b, c, d in product(forms, repeat=4)
    }
    assert len(residuals) == 64 and 0 not in residuals
    costs = []
    for j in range(5):
        best = 0
        # A fresh bit contributes to a nonempty subset of c0,c1,c2,c3.
        # Enumerate independent contributions up to permutation of fresh bits.
        for masks in combinations(range(1, 16), j):
            if rank(masks) != j:
                continue
            active = sum(
                1 << v for v in range(8) if any(parity((2 * v + 1) & m) for m in masks)
            )
            # At active inputs exactly half the fresh-bit assignments work.
            errors = min((r & ~active).bit_count() for r in residuals)
            best = max(best, 16 - active.bit_count() - 2 * errors)
        costs.append(Fraction(best, 16))
    assert costs == [Fraction(n, 16) for n in (14, 12, 10, 9, 8)]
    return costs


def four_normals():
    forms = [linear(i, 4) for i in range(16)]
    units = [forms[1 << i] for i in range(4)]
    quadratics = [65535, *units] + [x & y for x, y in combinations(units, 2)]
    products = {}
    triples = 0
    for masks in combinations(range(1, 16), 3):
        if rank(masks) < 3:
            continue
        triples += 1
        x, y, z = (forms[m] for m in masks)
        cube = x & y & z
        # Extract each cubic coefficient by summing on its coordinate face.
        kernel = sum(parity(cube & ~u) << i for i, u in enumerate(units))
        assert kernel and all(not parity(kernel & m) for m in masks)
        products[kernel] = cube
    assert len(products) == 15 and triples == 420
    required = Counter()
    for missing in range(5):
        for omitted in combinations(range(1, 16), missing):
            points = 65535 ^ sum(1 << x for x in omitted)
            rows = [q & points for q in quadratics]
            r = rank(rows)
            outside = [
                k for k, cube in products.items() if rank([*rows, cube & points]) > r
            ]
            assert len(outside) >= 8 and rank(outside) == 4
            required[len(outside)] += 1
    assert required == {8: 1260, 12: 560, 14: 105, 15: 16}

    # Different exposure normals, with arbitrary constant terms.
    for x, y in combinations(forms[1:], 2):
        for a, b in product((0, 65535), repeat=2):
            p, q = x ^ a, y ^ b
            shared = sum(1 if (p | q) >> i & 1 else 2 for i in range(16))
            separate = sum(4 >> (((p >> i) & 1) + ((q >> i) & 1)) for i in range(16))
            assert shared == 20 and separate == 36
    # At rank five all 31 line quotients would have at most eleven labels.
    assert max(s for s in range(23) if comb(s, 2) >= 31 * (s - 11)) == 13
    return {
        "independent_triples": triples,
        "external_directions_histogram": dict(required),
    }


def collision_maxima(d):
    # Enumerate every linear map on the labels of weight at most two.
    maxima = []
    for j in range(1, d + 1):
        best = 0
        for images in product(range(1 << j), repeat=d):
            if rank(images) != j:
                continue
            fibers = Counter([0, *images])
            fibers.update(a ^ b for a, b in combinations(images, 2))
            best = max(best, sum(x * x for x in fibers.values()))
        maxima.append(best)
    return maxima


def thresholds():
    p = triple_costs()
    fibers = {d: collision_maxima(d) for d in (3, 4)}
    assert fibers == {3: [25, 13, 7], 4: [65, 35, 19, 11]}
    # Compare log2(x)/a and log2(y)/b by comparing x^b and y^a.
    bases = {3: Fraction(8, 7), 4: Fraction(16, 11), 5: Fraction(8, 5)}
    assert bases[3] ** 4 < bases[4] ** 3
    assert bases[4] ** 5 < bases[5] ** 4
    for j, prob in enumerate(p):
        assert bases[3] ** (3 + j) <= (1 / prob) ** 3
        if j >= 2:
            assert bases[5] ** (3 + j) <= (1 / prob) ** 5
    for prob, dimensions in [
        (Fraction(1, 2), 5),
        (Fraction(9, 16), 6),
        (Fraction(5, 8), 5),
        (Fraction(13, 32), 5),
    ]:
        assert bases[5] ** dimensions <= (1 / prob) ** 5
    for d, counts in fibers.items():
        for j, size in enumerate(counts, 1):
            ratio = Fraction((1 << j) * size, counts[-1] ** 2)
            assert ratio**d <= bases[d] ** j
            assert (ratio**d == bases[d] ** j) == (j == d)
    return {
        "triple_success_maxima": list(map(str, p)),
        "fiber_square_maxima": fibers,
        "alpha3_alpha4_beta": [round(log2(x) / d, 9) for d, x in bases.items()],
    }


def coverage_example(labels, q, selected):
    """Certify the best real codimension for the kernel of these binary labels."""
    n, d = len(labels), len(selected)
    checks = [sum((x >> i & 1) << j for j, x in enumerate(labels)) for i in range(q)]
    assert rank(checks) == q
    words = [w for w in range(1 << n) if all(not parity(h & w) for h in checks)]
    assert len(words) == 1 << (n - q)
    if d < q:
        # Codimension q would force all checks as reduced integer normals.
        # Test (T1) by membership in the span of all possible RHS terms.
        assert d == q - 1
        x, y, z = checks[:3]
        rhs = checks + [a & b for a in (x, y, z) for b in checks]
        assert rank([*rhs, x & y & z]) > rank(rhs)
    # Construct signed incidence equations and find a ternary lift of each word.
    rows = [[0] * n for _ in selected]
    for j, x in enumerate(labels):
        ends = [i for i, k in enumerate(selected) if x >> k & 1]
        assert len(ends) <= 2
        for t, i in enumerate(ends):
            rows[i][j] = 1 - 2 * t
    assert rank([checks[i] for i in selected]) == d
    for w in words:
        active = [j for j in range(n) if w >> j & 1]
        assert any(
            all(
                sum(row[j] * s for j, s in zip(active, signs, strict=True)) == 0
                for row in rows
            )
            for signs in product((-1, 1), repeat=len(active))
        )
    return {"n": n, "k": n - q, "minimum_dimension": n - d}


def largest_fiber(lifts, mask):
    groups = defaultdict(list)
    for s in lifts:
        groups[s & ~mask].append(s & mask)
    return max(groups.values(), key=len)


def multiplicities():
    # Four visible pairs and one hidden sign, all magnitudes at most three.
    # Sign reversals translate the readings. Sort each pair and permute sites.
    pairs = list(combinations_with_replacement(range(4), 2))
    signs = list(product((-1, 1), repeat=9))
    systems = affine = tested = both = 0
    for sites in combinations_with_replacement(pairs, 4):
        for hidden in range(4):
            systems += 1
            lifts = defaultdict(list)
            for row in signs:
                if hidden * row[8] + sum(
                    a * row[2 * i] + b * row[2 * i + 1]
                    for i, (a, b) in enumerate(sites)
                ):
                    continue
                w = sum((row[2 * i] != row[2 * i + 1]) << i for i in range(4))
                lifts[w].append(sum((s < 0) << i for i, s in enumerate(row[::2])))
            if not lifts:
                continue
            offset = min(lifts)
            code = {w ^ offset for w in lifts}
            if any(x ^ y not in code for x, y in combinations(code, 2)):
                continue
            affine += 1
            max_rank = 0
            for diff in code:
                # No supported nonzero codeword iff these check columns are independent.
                mask = max(
                    (
                        a
                        for a in range(16)
                        if not a & ~diff and all(not c or c & ~a for c in code)
                    ),
                    key=int.bit_count,
                )
                r = mask.bit_count()
                max_rank = max(max_rank, r)
                for w, left in lifts.items():
                    right = lifts[w ^ diff]
                    # Clear the logarithms in the pair inequality with n+h = 5.
                    assert (len(left) * len(right)) ** 2 <= 1 << (4 * 5 - r)
                    s = largest_fiber(left, mask)
                    t = largest_fiber(right, mask)
                    size = len(s) * len(t)
                    assert size**2 <= 1 << (3 * r)
                    # Two bitsets encode a coordinatewise sum or difference.
                    assert len({(a & b, a ^ b) for a in s for b in t}) == size
                    assert len({(a & ~b, b & ~a) for a in s for b in t}) == size
                    tested += 1
                    both += min(len(s), len(t)) > 1
            total = prod(map(len, lifts.values()))
            assert total**4 <= 1 << ((4 * 5 - max_rank) * len(code))
    assert (systems, affine, tested, both) == (2860, 873, 143904, 4)
    return {
        "systems": systems,
        "affine": affine,
        "word_pairs": tested,
        "both_fibers_nontrivial": both,
    }


def run():
    return {
        **thresholds(),
        **four_normals(),
        "coverage": [
            coverage_example(range(1, 8), 3, (0, 1)),
            coverage_example(range(1, 10), 4, (0, 1, 3)),
            coverage_example(
                [i for i in range(1, 16) if i.bit_count() <= 2], 4, range(4)
            ),
        ],
        "multiplicity": multiplicities(),
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(run(), indent=2))
