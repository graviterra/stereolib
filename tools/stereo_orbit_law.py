"""Compare populations of equally spaced E/Z sites up to one common ring map.

Each input file has one E/Z word and a positive integer multiplicity per
line, separated by whitespace. Repeated words add. The two totals can differ.
Output gives the first order at which the exact laws differ for independent
draws with a common unknown rotation or reflection. A matching map sends site
i of the first population to (sign*i + shift) mod n in the second (zero based).

This action assumes that the whole dihedral group is admissible and each
site's E/Z bit is invariant under changing the direction of traversal.
"""

import argparse
import json
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from math import gcd
from pathlib import Path


def read_counts(path):
    counts = Counter()
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip():
            continue
        try:
            word, count = line.split()
            if not count.isascii() or not count.isdecimal():
                raise ValueError
            count = int(Decimal(count))
            if count < 1:
                raise ValueError
        except ValueError as exc:
            raise ValueError(
                f"{path} line {number} requires a word and positive count"
            ) from exc
        counts[word] += count
    return counts


def _encode(counts, n):
    table = {}
    for word, mass in counts.items():
        if not isinstance(word, str) or len(word) != n or set(word) - set("EZ"):
            raise ValueError("expected E/Z words of the same positive length")
        if type(mass) is not int or mass <= 0:
            raise ValueError("expected positive integer counts")
        mask = int(word[::-1].replace("E", "1").replace("Z", "0"), 2)
        table[mask] = mass
    return table


def _overlaps(n, source, target):
    """Yield all dot products, including repeats from nontrivial stabilizers."""
    limit = (1 << n) - 1
    for sign in (1, -1):
        dots = [0] * n
        for mask, mass in source.items():
            if sign == -1:
                # Reverse positions 1 through n-1, leaving position zero fixed.
                mask = int(f"{mask:0{n}b}"[-2::-1] + str(mask & 1), 2)
            for k in range(n):
                dots[k] += mass * target.get(mask, 0)
                mask = ((mask << 1) & limit) | (mask >> (n - 1))
        for shift, dot in enumerate(dots):
            yield sign, shift, dot


def compare(left, right):
    """Compare nonempty mappings of E/Z words to positive integer counts."""
    if not left or not right:
        raise ValueError("both populations must be nonempty")
    first = next(iter(left))
    if not isinstance(first, str) or not first:
        raise ValueError("expected a nonempty E/Z word")
    n = len(first)
    x, y = _encode(left, n), _encode(right, n)
    a, b = sum(x.values()), sum(y.values())
    total = a * b // gcd(a, b)
    x = {m: c * (total // a) for m, c in x.items()}
    y = {m: c * (total // b) for m, c in y.items()}
    norms = sum(v * v for v in x.values()) + sum(v * v for v in y.values())
    terms = Counter()
    for sign, shift, dot in _overlaps(n, x, y):
        if 2 * dot == norms:
            return {"map": {"sign": sign, "shift": shift}, "first_difference": None}
        terms[dot] -= 2
    for pop in (x, y):
        terms.update(dot for _, _, dot in _overlaps(n, pop, pop))

    # Expanding the squared tensor distance leaves only relative maps.
    # Compare all maps directly above so an unexpected theorem failure
    # cannot be mistaken for equivalence.
    for k in range(1, 11):
        delta = sum(mult * dot**k for dot, mult in terms.items())
        if delta < 0:
            raise ArithmeticError("negative squared distance")
        if delta:
            # The normalized fraction can exceed the integer-to-string digit
            # limit even if both files use short decimal counts.
            gap = Fraction(delta, 2 * n * total ** (2 * k))
            value = str(Decimal(gap.numerator))
            if gap.denominator != 1:
                value += "/" + str(Decimal(gap.denominator))
            return {
                "map": None,
                "first_difference": k,
                "squared_tensor_distance": value,
            }
    raise ArithmeticError("inequivalent rational populations agree through order ten")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    args = parser.parse_args()
    try:
        answer = compare(read_counts(args.left), read_counts(args.right))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(answer, indent=2))


if __name__ == "__main__":
    main()
