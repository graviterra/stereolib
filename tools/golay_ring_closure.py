"""No-extra-site integer closure for the binary and extended Golay codes.

The leftmost site is the constant coefficient of a cyclic polynomial
modulo x^23 + 1. The generator is 1 + x + x^5 + x^6 + x^7 + x^9 + x^11.
For length 24, append an even parity bit. Z means zero and E means one.
An optional offset translates this code by bitwise XOR.
"""

import argparse
import json
from functools import lru_cache
from itertools import combinations

from contact_codes import basis, span
from signed_ring_flow import orient

# Hexadecimal vertex names. Each consecutive pair of strings gives the Z
# and E options for one site. Signs alternate within each string.
OPTIONS = (
    ("045A", "2378"),
    ("36", "1B"),
    ("0B", "8A"),
    ("2A", "89"),
    ("39", "4A"),
    ("57", "29"),
    ("36", "15"),
    ("3B", "09"),
    ("56", "4A"),
    ("2A", "47"),
    ("13", "46"),
    ("58", "27"),
    ("19", "8B"),
    ("28", "36"),
    ("7B", "59"),
    ("34", "17"),
    ("47", "19"),
    ("14", "08"),
    ("02", "AB"),
    ("07", "9B"),
    ("15", "06"),
    ("5B", "26"),
    ("6A", "08"),
)
# One additional balance equation, active only on the E alternative.
EXTENSION = {1: 1, 3: -1, 8: -1, 12: 1, 13: -1, 17: 1, 20: 1, 23: 1}
SCORES = tuple(9**i for i in range(11)) + (0, 9**11)


@lru_cache(maxsize=2)
def _unshifted(n):
    pairs = []
    coeffs = []
    for i in range(n):
        choices = []
        for bit in (0, 1):
            name = OPTIONS[i][bit] if i < 23 else ""
            v = tuple((int(x, 16), (-1) ** j) for j, x in enumerate(name))
            if n == 24 and bit and i in EXTENSION:
                v += ((12, EXTENSION[i]),)
            choices.append(v)
        z, e = (sum(SCORES[j] * t for j, t in v) for v in choices)
        pairs.append(tuple(choices))
        coeffs.append((z + e, z - e))
    return tuple(pairs), tuple(coeffs)


def _validate(n, offset):
    if type(n) is not int or n not in (23, 24):
        raise ValueError("expected 23 or 24 sites")
    if type(offset) is not int or not 0 <= offset < 1 << n:
        raise ValueError("offset must be a nonnegative integer fitting the site count")


def build(n=23, offset=0):
    """Return sparse Z/E vector pairs and (right, left) coefficients.

    Bit i of the integer offset acts on site i. Swapping its alternatives
    preserves the right coefficient and negates the left coefficient.
    """
    _validate(n, offset)
    pairs, coeffs = _unshifted(n)
    return (
        [p[::-1] if offset >> i & 1 else p for i, p in enumerate(pairs)],
        [(a, -b if offset >> i & 1 else b) for i, (a, b) in enumerate(coeffs)],
    )


def lift_with_trials(word, offset=0):
    """Also return how many prescribed edge orientations were tried."""

    if not isinstance(word, str) or set(word) - {"E", "Z"}:
        raise ValueError("expected a string of E and Z letters")
    n = len(word)
    _validate(n, offset)
    pairs, coeffs = _unshifted(n)
    bits = [int(ch == "E") ^ ((offset >> i) & 1) for i, ch in enumerate(word)]
    vectors = [pair[bit] for pair, bit in zip(pairs, bits, strict=True)]
    parity = 0
    for vector in vectors:
        for j, _ in vector:
            parity ^= 1 << j
    if parity:
        raise ValueError("word fails the Golay parity checks")

    # Fix the sign of the four-entry vector and, if present, the final
    # parity site. If k of the seven marked sites are E, the final letter
    # has bit k mod 2. Choose floor(k/2) positive marked contributions.
    active = [i for i in EXTENSION if n == 24 and i < 23 and bits[i]]
    free = [i for i in range(1, 23) if i not in active]
    edges = [(vectors[i][0][0], vectors[i][1][0]) for i in free]
    for trial, positive in enumerate(combinations(active, len(active) // 2), 1):
        right = [1] * n
        demand = [0] * 12
        for j, t in vectors[0]:
            demand[j] = -t
        for i in active:
            right[i] = EXTENSION[i] * (1 if i in positive else -1)
            for j, t in vectors[i]:
                if j < 12:
                    demand[j] -= t * right[i]
        try:
            signs = orient(edges, demand)
        except ValueError:
            continue
        for i, s in zip(free, signs, strict=True):
            right[i] = s
        if sum(
            (a - b if bit else a + b) * s
            for (a, b), bit, s in zip(coeffs, bits, right, strict=True)
        ):
            raise ArithmeticError("inconsistent signed closure")
        return [
            (s, -s if ch == "E" else s) for s, ch in zip(right, word, strict=True)
        ], trial
    raise ArithmeticError("no orientation found for an admissible word")


def lift(word, offset=0):
    """One sign pair per letter, equal for Z and opposite for E."""
    return lift_with_trials(word, offset)[0]


def canonical_generators(n):
    g = sum(1 << j for j in (0, 1, 5, 6, 7, 9, 11))
    generators = [g << i for i in range(12)]
    if n == 24:
        generators = [x | ((x.bit_count() % 2) << 23) for x in generators]
    return generators


def reorder(rows, order):
    return basis(sum(((x >> j) & 1) << i for i, j in enumerate(order)) for x in rows)


def heptads(rows):
    """Puncture position 23 if present. Record the seven-element supports."""
    return sorted(
        x for x in span([v & ((1 << 23) - 1) for v in rows]) if x.bit_count() == 7
    )


def frame(blocks, seven, anchor):
    """Index the other fifteen positions by the triples they complete.

    Return None when the required incidences fail. Equality of row spaces
    is checked separately so a collision cannot accept a different code.
    """
    fixed = sum(1 << i for i in seven)
    others = {i: 0 for i in range(23) if i != anchor and not (fixed >> i & 1)}
    completions = {}
    for x in blocks:
        if (x >> anchor & 1) and (x & fixed).bit_count() == 3:
            completions[x & fixed] = x
    if len(completions) != 35:
        return None
    for bit, triple in enumerate(combinations(seven, 3)):
        x = completions[sum(1 << i for i in triple)]
        for i in others:
            if x >> i & 1:
                others[i] |= 1 << bit
    if len(set(others.values())) != 15:
        return None
    return (*seven, anchor, *sorted(others, key=others.get))


def frame_candidates(rows, n):
    blocks = heptads(rows)
    if len(blocks) != 253:
        return
    seven = [i for i in range(23) if blocks[0] >> i & 1]
    anchor = next(i for i in range(23) if i not in seven)
    for _ in range(2):
        order = frame(blocks, seven, anchor)
        if order:
            yield order + ((23,) if n == 24 else ())
        seven[0], seven[1] = seven[1], seven[0]


def site_map(n, rows):
    """Map each input position to a cyclic Golay position, or return None."""
    if n not in (23, 24) or len(rows) != 12:
        return None
    reference = canonical_generators(n)
    if basis(reference) == basis(rows):
        return tuple(range(n))
    target = next(frame_candidates(reference, n))
    canonical = reorder(reference, target)
    for candidate in frame_candidates(rows, n):
        if reorder(rows, candidate) == canonical:
            result = [0] * n
            for i, j in zip(candidate, target, strict=True):
                result[i] = j
            return tuple(result)
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sites", type=int, choices=(23, 24))
    parser.add_argument("--offset", help="binary translation string, first site first")
    parser.add_argument("--word", help="also give one signing of this E/Z word")
    args = parser.parse_args()
    n = args.sites
    base = "0" * n if args.offset is None else args.offset
    if len(base) != n or set(base) - {"0", "1"}:
        parser.error("offset needs one binary digit per site")
    offset = int(base[::-1], 2)
    _, coeffs = build(n, offset)
    output = {
        "sites": n,
        "offset": base,
        "dimension": 12,
        "forced_Z": 0,
        "coefficients": coeffs,
    }
    if args.word is not None:
        if len(args.word) != n:
            parser.error("word length must equal the site count")
        try:
            output.update(word=args.word, signs=lift(args.word, offset))
        except ValueError as exc:
            parser.error(str(exc))
    print(json.dumps(output, indent=2))


if __name__ == "__main__":
    main()
