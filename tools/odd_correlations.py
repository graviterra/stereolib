"""Compare two cyclic sign words by odd correlations of orders 1, 3, 5 and 7.

Characters are products at distinct positions. A 0 represents +1, a 1
represents -1. The default compares a word with its reflection. This tests
mirror equivalence of a uniform ring with oriented face signs. With a second
word, equality tests rotation up to the common all-zero odd-correlation
class of words admitting a shift to their own complement. Standard Python.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction


def krawtchouk(n, d, k):
    """Coefficient of t^k in (1-t)^d (1+t)^(n-d)."""
    if k < 0 or k > n:
        return 0
    u, v = 0, 1
    for j in range(k):
        u, v = v, ((n - 2 * d) * v - (n - j + 1) * u) // (j + 1)
    return v


def interval_sum(words, fixed, free, extra):
    """Sum over sets containing fixed and selecting extra sites from free."""
    n = free.bit_count()
    if extra > n:
        return 0
    return sum(
        (1 - 2 * ((x & fixed).bit_count() & 1))
        * krawtchouk(n, (x & free).bit_count(), extra)
        for x in words
    )


def localize(positive, negative, n, k):
    """Find k sites with a positive signed sum, given a positive total.

    Split by the least remaining site. The two halves can have either sign.
    Keep a half with strictly positive sum, then fix the surviving site.
    """

    def suffix(start, fixed, extra):
        free = (1 << n) - (1 << start)
        return interval_sum(positive, fixed, free, extra) - interval_sum(
            negative, fixed, free, extra
        )

    prefix = start = 0
    for j in range(k):
        low, high = start, n
        left = suffix(low, prefix, k - j)
        if left <= 0:
            raise ArithmeticError("nonpositive localization total")
        while high - low > 1:
            mid = (high + low) // 2
            tail = suffix(mid, prefix, k - j)
            if left > tail:
                high = mid
            else:
                low, left = mid, tail
        prefix |= 1 << low
        start = low + 1
    return prefix


def rotations(word):
    if not isinstance(word, str) or not word or set(word) - set("01"):
        raise ValueError("expected a nonempty word of zeros and ones")
    n = len(word)
    x = int(word[::-1], 2)
    return [(x >> i) | ((x & ((1 << i) - 1)) << (n - i)) for i in range(n)]


def correlation(words, mask):
    return Fraction(
        sum(1 - 2 * ((x & mask).bit_count() & 1) for x in words), len(words)
    )


def _distances(fixed, words):
    return Counter((fixed ^ w).bit_count() for w in words)


def compare(x, y):
    a, b = rotations(x), rotations(y)
    n = len(a)
    if len(b) != n:
        raise ValueError("word lengths differ")
    full = (1 << n) - 1
    rotation = a.index(b[0]) if b[0] in a else None
    anti_a = full ^ a[0] in a
    anti_b = full ^ b[0] in b
    out = {
        "length": n,
        "rotation": rotation,
        "antiperiods": [anti_a, anti_b],
        "first_difference": None,
        "positions": None,
        "squared_distances": {},
    }
    out.update(orbit_scores(a, b, n, range(1, min(n, 7) + 1, 2)))
    if (out["first_difference"] is None) != (
        rotation is not None or (anti_a and anti_b)
    ):
        raise ArithmeticError("odd correlations disagree with the direct shift test")
    return out


def orbit_scores(a, b, n, degrees):
    """Two equal-size lists from the same finite signed permutation action."""
    out = {"first_difference": None, "positions": None, "squared_distances": {}}
    aa, bb, ab = _distances(a[0], a), _distances(b[0], b), _distances(a[0], b)
    for k in degrees:

        def energy(hist, degree=k):
            return sum(mult * krawtchouk(n, d, degree) for d, mult in hist.items())

        left = energy(aa) - energy(ab)
        right = energy(bb) - energy(ab)
        total = Fraction(left + right, len(a))
        if total < 0:
            raise ArithmeticError("negative sum of squares")
        out["squared_distances"][k] = str(total)
        if total and out["first_difference"] is None:
            u, v = (a, b) if left > 0 else (b, a)
            mask = localize([u[0] ^ w for w in u], [u[0] ^ w for w in v], n, k)
            first, second = correlation(a, mask), correlation(b, mask)
            if first == second or mask.bit_count() != k:
                raise ArithmeticError("invalid cyclic witness")
            out.update(
                first_difference=k,
                positions=[i for i in range(n) if mask >> i & 1],
                values=[str(first), str(second)],
            )
    return out


def ring_smiles(word):
    """One CHF group per position. Ring-digit placement swaps two end slots."""
    if len(word) < 3 or set(word) - set("01"):
        raise ValueError("expected at least three binary positions")

    def atom(i, ch):
        tag = "@" * (1 + (int(ch) ^ (i in (0, len(word) - 1))))
        suffix = "1" if i == 0 else ("1F" if i == len(word) - 1 else "(F)")
        return "[C" + tag + "H]" + suffix

    return "F" + "".join(atom(i, b) for i, b in enumerate(word))


def example_seven():
    """A length-720 sign word with a first mirror difference at order seven."""

    def sign(i):
        h = i % 8
        if h in (0, 4):
            f = 1 if i % 9 in (8, 0, 1) else -1
            return f if h == 0 else -f
        if h % 2:
            g = 1 if min(i % 5, (-i) % 5) == 1 + int(i % 3 == 1) else -1
            return g if h in (1, 7) else -g
        return 1 if i % 16 in (2, 14) else -1

    return "".join("0" if sign(i) > 0 else "1" for i in range(720))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--word")
    source.add_argument("--seven", action="store_true")
    parser.add_argument("--other")
    parser.add_argument("--smiles", action="store_true")
    args = parser.parse_args()
    try:
        word = example_seven() if args.seven else args.word
        if args.smiles:
            if args.other is not None:
                parser.error("--smiles takes one word")
            print(ring_smiles(word))
        else:
            other = word[::-1] if args.other is None else args.other
            result = compare(word, other)
            if args.other is None:
                result["mirror_matches"] = result["first_difference"] is None
            print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
