"""Proper-rotation classes of the ideal C72H144 family.

Every sign here is determined in the exact real tower. The path statistic
uses fourth powers of lengths on three edges times an oriented volume.
It is a pseudoscalar for unlabelled point sets. Its zero set is tested
only on these ideal lifts. No error tolerance for its sign is assumed.
"""

from __future__ import annotations

import argparse
import json
from collections.abc import Iterator
from functools import cache
from itertools import combinations
from typing import Any

if __package__:
    from . import ring_unlabelled_audit as u
else:
    import ring_unlabelled_audit as u

r = u.r
check = u.check
N = 12
MASK = (1 << N) - 1


@cache
def proper(word: int) -> int:
    """Minimum under rotations and complemented reversals of the 12 cells."""
    check(0 <= word <= MASK, "expected a 12-bit word")
    rev = sum(((word >> j) & 1) << (-j % N) for j in range(N))
    return min(
        ((x >> i) | (x << (N - i))) & MASK for x in (word, MASK ^ rev) for i in range(N)
    )


def is_chiral(word: int) -> bool:
    return proper(word) != proper(MASK ^ word)


def pseudoscalar(p: r.Frame) -> r.F:
    """Sum det(Aij (xi-xj), gi, gj) over i<j, gi=sum_j Aij (xj-xi).

    For integral coordinate numerators the omitted denominator is DEN**15.
    """
    zero = (r.ZERO, r.ZERO, r.ZERO)
    g = [zero] * len(p)
    vectors: list[tuple[int, int, r.Point]] = []
    for i, j in combinations(range(len(p)), 2):
        x, y, z = r.minus(p[i], p[j])
        a = r.sq(r.squared(p[i], p[j]))
        v = (r.mul(a, x), r.mul(a, y), r.mul(a, z))
        vectors.append((i, j, v))
        g[i] = r.minus(g[i], v)
        g[j] = r.plus(g[j], v)
    total = r.ZERO
    for i, j, v in vectors:
        total = r.add(total, r.dot(v, r.cross(g[i], g[j])))
    return total


def triples(word: int) -> Iterator[int]:
    for triple in combinations((j for j in range(N) if word >> j & 1), 3):
        yield sum(1 << j for j in triple)


def evaluate(word: int, coefficients: dict[int, r.F]) -> r.F:
    """The odd degree-at-most-four sign function has degree at most three.

    All words of weight <= 2 have a reflection. Hence the multilinear
    polynomial in ordinary inclusion bits consists of triple terms only.
    """
    total = r.ZERO
    for triad in triples(word):
        if not is_chiral(triad):
            continue
        rep = u.canonical(triad)
        v = coefficients[rep]
        total = (r.add if proper(rep) == proper(triad) else r.sub)(total, v)
    return total


def audit() -> dict[str, Any]:
    full = sorted({u.canonical(w) for w in range(MASK + 1)})
    oriented = {proper(w) for w in range(MASK + 1)}
    chiral = [w for w in full if is_chiral(w)]
    check((len(full), len(oriented), len(chiral)) == (122, 192, 70), "orbit counts")
    check(all(not is_chiral(w) for w in full if w.bit_count() <= 2), "low weight")
    seeds = [w for w in chiral if w.bit_count() == 3]
    check(len(seeds) == 7, "expected seven chiral triples")
    coefficients = {w: pseudoscalar(r.ideal(w)) for w in seeds}
    signs = {}
    for w in full:
        v = evaluate(w, coefficients)
        signs[w] = r.sign(v)
        check(bool(signs[w]) == is_chiral(w), "chirality test")
        check(r.sign(r.add(v, evaluate(MASK ^ w, coefficients))) == 0, "mirror")
    check(not is_chiral(107) and is_chiral(151), "histogram pair")
    return {
        "model": "Ideal C72H144, arbitrary atom permutations",
        "classes": len(full),
        "proper_classes": len(oriented),
        "achiral": len(full) - len(chiral),
        "mirror_pairs": len(chiral),
        "coefficient_denominator": r.DEN**15,
        "coefficient_numerators": coefficients,
        "sign_by_canonical_word": signs,
    }


def identify(word: int, sign: int, report: dict[str, Any]) -> int:
    """Combine a distance-based class and a signed statistic."""
    check(sign in (-1, 0, 1), "expected sign -1, 0 or 1")
    canonical = u.canonical(word)
    signs = report["sign_by_canonical_word"]
    expected = signs[canonical] if canonical in signs else signs[str(canonical)]
    check(bool(sign) == bool(expected), "inconsistent class and sign")
    return proper(canonical if sign == expected else MASK ^ canonical)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--identify", nargs=2, type=int, metavar=("WORD", "SIGN"))
    args = parser.parse_args()
    try:
        if args.identify:
            word, sign = args.identify
            check(
                0 <= word <= MASK and sign in (-1, 0, 1),
                "expected a 12-bit word and a sign of -1, 0 or 1",
            )
            out = {"proper_representative": identify(word, sign, audit())}
        else:
            out = audit()
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(out, indent=2))
