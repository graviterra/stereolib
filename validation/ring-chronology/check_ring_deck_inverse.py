"""Finite certificates for the three compact examples and the population inverse."""

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, product
from math import gcd, isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import ring_deck_geometry as geo
import ring_deck_inverse as inv
from flexible_six import SCALE, require
from halocycloalkane_priority import assignments


def rule(bits):
    hands = [v for b in bits for v in (b == "1", None, None)]
    aa = assignments([6, 1, 1] * len(bits), hands)[::3]
    require(
        all(a.rule == "4b" and a.descriptor in ("R", "S") for a in aa), "incomplete"
    )
    return "".join(a.descriptor for a in aa), max(a.distance for a in aa) // 3


def necklaces(n):
    """One shift representative per binary word by prefix period."""
    a = [0] * (n + 1)

    def generate(j, p, x):
        if j > n:
            if n % p == 0:
                yield x
            return
        b = a[j - p]
        a[j] = b
        yield from generate(j + 1, p, 2 * x + b)
        if b == 0:
            a[j] = 1
            yield from generate(j + 1, j, 2 * x + 1)

    yield from generate(1, 1, 0)


def rotate(x, i, n):
    return ((x >> i) | (x << (n - i))) & ((1 << n) - 1)


def packed_rule(x, n):
    """In bit i compare left and right arms at every root in parallel."""
    full = (1 << n) - 1
    a, b = rotate(x, 1, n), rotate(x, n - 1, n)
    done = win = 0
    for d in range(2, n // 2 + 1):
        right = rotate(x, d, n) ^ a
        left = rotate(x, n - d, n) ^ b
        fresh = (right ^ left) & ~done
        win |= fresh & left
        done |= fresh
        if done == full:
            return x ^ win
    return None


def orbit(x, n):
    rev = int(format(x, f"0{n}b")[::-1], 2)
    return {
        rotate(w, i, n) ^ flip
        for w in (x, rev)
        for i in range(n)
        for flip in (0, 2**n - 1)
    }


def census(n):
    """Compare indexed assignments after all alignments, including periodic ties."""
    total = complete = 0
    pairs = set()
    seen = {}
    for x in necklaces(n):
        total += 1
        g = packed_rule(x, n)
        if g is None:
            continue
        complete += 1
        shifts = [rotate(g, j, n) for j in range(n)]
        low = min(shifts)
        for j, v in enumerate(shifts):
            if v != low:
                continue
            # A simultaneous rotation complements both state words when odd.
            y = rotate(x, j, n) ^ ((1 << n) // 3)
            ac = bytes((y & rotate(y, r, n)).bit_count() for r in range(n // 2 + 1))
            key = (low, ac)
            if key in seen:
                ox = orbit(x, n)

                def triple(a):
                    return [
                        (a & rotate(a, i, n) & rotate(a, j, n)).bit_count()
                        for i, j in combinations(range(1, n), 2)
                    ]

                for z, w in seen[key]:
                    if z in ox:
                        continue
                    pairs.add(tuple(sorted((min(ox), min(orbit(z, n))))))
                    require(triple(y) != triple(w), "earlier triple collision")
                seen[key].append((x, y))
            else:
                seen[key] = [(x, y)]
    require(n * total == sum(1 << gcd(i, n) for i in range(n)), "necklace count")
    require(len(pairs) == int(n in (12, 18, 20)), "pair census")
    return [n, total, complete, len(pairs)]


def lengths(n):
    """Enclose all methyl distances by gap and unordered states, in millipm."""
    cell = geo.build(geo.sin_half(n))
    p = [atom.point for atom in cell.atoms if atom.owner == 3 and not atom.hydrogen]
    q = p
    result = {}
    for gap in range(1, n // 2 + 1):
        q = list(map(cell.move, q))
        for i, j in ((0, 0), (0, 1), (1, 1)):
            a, b = p[i], q[j]
            lo = geo.distance2(a, b)
            hi = sum(max(abs(v.lo), abs(v.hi)) ** 2 for v in a - b)
            result[gap, i, j] = isqrt(lo) * 1000 // SCALE, 1 + isqrt(hi) * 1000 // SCALE
    spans = sorted(result.values())
    require(all(b < c for (_, b), (c, _) in pairwise(spans)), "overlap")
    # Check against every distance with a ring endpoint, in both directions.
    ring = [atom.point for atom in cell.atoms if atom.owner < 3 and not atom.hydrogen]
    q = ring + p
    for gap in range(n // 2 + 1):
        for i, a in enumerate(ring + p):
            for j, b in enumerate(q):
                if min(i, j) >= 3 or (not gap and i == j):
                    continue
                lo = isqrt(geo.distance2(a, b)) * 1000 // SCALE
                upper = sum(max(abs(v.lo), abs(v.hi)) ** 2 for v in a - b)
                hi = 1 + isqrt(upper) * 1000 // SCALE
                require(
                    all(hi < u or v < lo for u, v in spans),
                    "methyl and ring distance overlap",
                )
        q = list(map(cell.move, q))
    return result


def compact(n, bits):
    k = 3 if n == 12 else 4
    require(int(bits[1], 2) not in orbit(int(bits[0], 2), n), "same or mirror")
    cip, depth = zip(*(rule(x) for x in bits), strict=True)
    require(cip[0] == cip[1], "letters")
    for x in bits:
        # The packed code reads bit zero first.
        r = packed_rule(int(x[::-1], 2), n)
        require(
            format(r, f"0{n}b")[::-1] == cip[0].translate(str.maketrans("SR", "01")),
            "bit order",
        )
    states = list(map(inv.states, bits))
    through = 0
    directed_differences = 0
    directions = (1, -1) if n == 18 else (1,)
    for size in range(1, k):
        for rest in combinations(range(1, n), size - 1):

            def counts(y, rest=rest):
                return Counter(
                    tuple(y[(i + e * d) % n] for d in (0, *rest))
                    for i in range(n)
                    for e in directions
                )

            require(counts(states[0]) == counts(states[1]), "unequal lower order")
            through += 1
            if n == 18 and size == 3:
                one_counts = [
                    sum(all(y[(i + d) % n] for d in (0, *rest)) for i in range(n))
                    for y in states
                ]
                directed_differences += int(one_counts[0] != one_counts[1])
                if rest == (1, 6):
                    require(one_counts == [3, 2], "directed example")
    interval = lengths(n)

    def shapes(y):
        def key(sites):
            return tuple(
                sorted(
                    (min(j - i, n - j + i), *sorted((y[i], y[j])))
                    for i, j in combinations(sites, 2)
                )
            )

        return Counter(map(key, combinations(range(n), k)))

    a, b = map(shapes, states)
    example = next(t for t in a - b if len(t) == len(set(t)))
    return {
        "CIP": cip[0],
        "max_depth_in_marks": depth,
        "lower_order_offsets": through,
        "directions": len(directions),
        "different_directed_triples": directed_differences,
        "order": k,
        "bags_to_replace": sum((a - b).values()),
        "example": example,
        "millipm": [interval[t] for t in example],
        "counts": [a[example], b[example]],
    }


def blocks():
    a, b = inv.TILES
    for x, y in product((a, b), repeat=2):
        require(rule(x + y) == ("SSRR" * 16, 3), "block rule")
    diff = {i for i, (p, q) in enumerate(zip(a, b, strict=True)) if p != q}
    aligned = [
        (j, e)
        for j in range(32)
        for e in (1, -1)
        if all((j + e * i) % 32 in diff for i in inv.PHASES)
    ]
    require(aligned == [(0, 1)], "ambiguous alignment")
    for word, expected in ((a, (0, 0, 1, 1)), (b, (1, 1, 0, 0))):
        require(
            tuple(inv.states(word)[i] for i in inv.PHASES) == expected,
            "sign of contrast",
        )
    return sorted(diff)


def panels(k):
    p = inv.design(k)
    n = 1 << k
    probs = [Fraction(2 * j, n * (n - 1)) for j in range(n)]
    obs = []
    charts = [inv.states(inv.chart(inv.signs(t))) for t in product((-1, 1), repeat=k)]
    for row in p["readings"]:
        counts = row["counts"]
        if k <= 4:
            require(
                [inv.methyl_count(y, row["offsets"]) for y in charts] == counts,
                "count model",
            )
        obs.append(sum(w * c for w, c in zip(probs, counts, strict=True)))
    require(inv.recover(p, obs) == probs, "wrong probabilities")
    for bad in ({"42": -100}, "42", 42, None, [True] * (n - 1), [0.0] * (n - 1)):
        try:
            inv.recover(p, bad)
        except ArithmeticError:
            pass
        else:
            raise ArithmeticError("invalid readings accepted")
    try:
        inv.recover(p, [-1] * (n - 1))
    except ArithmeticError:
        pass
    else:
        raise ArithmeticError("negative readings accepted")
    return {"marks": p["marks"], "rank": n, "direct_counts": k <= 4}


if __name__ == "__main__":
    print(
        json.dumps(
            {
                "geometry": geo.certificate(),
                "examples": {n: compact(n, x) for n, x in inv.EXAMPLES.items()},
                "variable_phases": blocks(),
                "panels": [panels(k) for k in range(1, 5)],
                "necklaces": [census(n) for n in range(8, 24, 2)],
            },
            indent=2,
        )
    )
