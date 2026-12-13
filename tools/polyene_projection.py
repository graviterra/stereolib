"""Bound all registered E/Z words from rounded projected carbon positions.

The ring is a sequence of 12-carbon blocks, each with a C=C between indices
5 and 6. Use ideal angles at vinyl and methylene carbons, 1.34 and 1.50
angstrom bonds and planar alkene sites. Input xy coordinates and the common
coordinate error are integers in units of 1/units_per_angstrom.

These are necessary tests for arbitrary inputs within the supported model.
A surviving sign pattern needs a separate realization proof. The companion
witnesses supply such proofs on the finite corpus. Running time and output
can be exponential in the number of alkene sites.
"""

import argparse
import json
from bisect import bisect_left, bisect_right
from itertools import pairwise
from math import isqrt
from pathlib import Path

from exact_cover import read_json


def multiply(x, y):
    p = [a * b for a in x for b in y]
    return min(p), max(p)


def oriented(x, sign):
    return x if sign > 0 else (-x[1], -x[0])


def total(values):
    a = b = 0
    for x, y in values:
        a += x
        b += y
    return a, b


def dot(p, q):
    return total(multiply(x, y) for x, y in zip(p, q, strict=True))


def length(x):
    lo, hi = x
    return (0 if lo <= 0 <= hi else min(lo * lo, hi * hi), max(lo * lo, hi * hi))


def magnitude(delta, bond):
    a, b = total(length(t) for t in delta)
    if a > bond * bond:
        raise ValueError("projected bond necessarily too long")
    top = bond * bond - a
    return isqrt(max(0, bond * bond - b)), isqrt(top) + (isqrt(top) ** 2 < top)


def difference(p, q, pad):
    return tuple((v - u - pad, v - u + pad) for u, v in zip(p, q, strict=True))


def arm(points, pad, unit):
    projected = [difference(x, y, pad) for x, y in pairwise(points)]
    d = [magnitude(edge, unit) for edge in projected]
    if any(x <= 0 for x, y in d):
        raise ValueError("cannot certify all five arm slopes are nonzero")
    signs = [1]
    for i in range(4):
        lo, hi = dot(projected[i], projected[i + 1])
        a, b = unit**2 // 3 - hi, unit**2 // 3 - lo
        lower, upper = multiply(d[i], d[i + 1])
        choices = [
            s
            for s in (1, -1)
            if max(a, oriented((lower, upper), s)[0])
            <= min(b, oriented((lower, upper), s)[1])
        ]
        if len(choices) != 1:
            raise ValueError("inconsistent or ambiguous consecutive arm signs")
        signs.append(signs[-1] * choices[0])
    return (
        total(oriented(z, s) for z, s in zip(d, signs, strict=True)),
        projected[0],
        d[0],
    )


def increments(data):
    if type(data) is not dict or set(data) != {"xy", "units_per_angstrom", "error"}:
        raise ValueError("expected xy, units_per_angstrom and error")
    pts, scale, eps = data["xy"], data["units_per_angstrom"], data["error"]
    if (
        type(scale) is not int
        or scale <= 0
        or scale % 100
        or type(eps) is not int
        or eps < 0
    ):
        raise ValueError(
            "positive scale divisible by 100 and nonnegative integer error required"
        )
    if (
        type(pts) is not list
        or len(pts) < 24
        or len(pts) % 12
        or any(
            type(p) is not list or len(p) != 2 or any(type(u) is not int for u in p)
            for p in pts
        )
    ):
        raise ValueError("expected at least two blocks of 12 integer xy pairs")
    single, double = scale * 3 // 2, scale * 134 // 100
    pad = 2 * eps
    contributions = []
    drift = 0
    for i in range(0, len(pts), 12):
        right, r, dr = arm(pts[i + 6 : i + 12], pad, single)
        left, l, dl = arm(pts[i : i + 6][::-1], pad, single)
        # u,v point outward at either end. Their dot transverse to the
        # alkene is u.v + single^2/4 by the two ideal 120 degree angles.
        lo, hi = dot(r, l)
        if max(abs(lo + single**2 // 4), abs(hi + single**2 // 4)) >= dl[0] * dr[0]:
            raise ValueError("transverse side test not certified")
        contributions.append((right, oriented(left, -1)))
        for a, b, size in (
            (i + 5, i + 6, double),
            (i + 11, (i + 12) % len(pts), single),
        ):
            drift += magnitude(difference(pts[a], pts[b], pad), size)[1]
    return contributions, drift


def possible_signs(contributions, drift):
    """Enumerate the same interval test as a direct four-way product.

    Work with twice the centres. The interval width is sign independent.
    Tabulate the smallest weights and prune larger partial sums using
    the total remaining radius. A mask bit of one represents a minus.
    """
    arms = [v for pair in contributions for v in pair]
    limit = 2 * drift + sum(b - a for a, b in arms)
    terms = sorted(
        ((a + b, 1 << i) for i, (a, b) in enumerate(arms)),
        key=lambda term: abs(term[0]),
    )
    cut = min(len(terms) // 2, 16)
    table = [(0, 0)]
    for weight, bit in terms[:cut]:
        table = [
            (c + s * weight, m | b) for c, m in table for s, b in ((1, 0), (-1, bit))
        ]
    table.sort()
    bounds = [limit]
    for weight, _ in terms:
        bounds.append(bounds[-1] + abs(weight))
    stack = [(len(terms), 0, 0)]
    while stack:
        k, value, mask = stack.pop()
        if abs(value) > bounds[k]:
            continue
        if k > cut:
            w, b = terms[k - 1]
            stack.extend(((k - 1, value + w, mask), (k - 1, value - w, mask | b)))
            continue
        first = bisect_left(table, (-limit - value, 0))
        last = bisect_right(table, (limit - value, 1 << len(terms)))
        for i in range(first, last):
            bits = mask | table[i][1]
            yield tuple(
                (-1 if bits >> j & 1 else 1, -1 if bits >> (j + 1) & 1 else 1)
                for j in range(0, len(terms), 2)
            )


def candidates(data):
    words = {}
    for signs in possible_signs(*increments(data)):
        word = "".join("Z" if r == l else "E" for r, l in signs)
        words.setdefault(word, []).append(signs)
    for group in words.values():
        group.sort(reverse=True)
    return words


def report(data):
    return {
        "candidate_sign_counts": {
            k: len(v) for k, v in sorted(candidates(data).items())
        }
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("projection", type=Path)
    print(json.dumps(report(read_json(parser.parse_args().projection)), indent=2))
