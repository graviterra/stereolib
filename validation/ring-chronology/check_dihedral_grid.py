"""Reproduce the nine-site census, biased binary witnesses and pair recovery proof.

A layout lists the physical positions of grid cells in row-major order.
Bit i is site i, with E=1. All group actions are simultaneous on a pair.
SymPy is used only for exact algebraic probabilities in the binary witnesses.
"""

import argparse
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path


def move(word, sign, shift):
    return sum(((word >> i) & 1) << ((sign * i + shift) % 9) for i in range(9))


ACTIONS = tuple(
    tuple(move(w, s, k) for w in range(512)) for s in (1, -1) for k in range(9)
)
KEY = tuple(map(min, zip(*ACTIONS)))


def grid():
    lines = tuple(7 << (3 * i) for i in range(3)) + tuple(73 << i for i in range(3))
    return tuple(
        w for w in range(512) if all((w & line).bit_count() % 2 == 0 for line in lines)
    )


BASE = grid()


def labelled(order):
    return tuple(
        sorted(sum(((w >> i) & 1) << order[i] for i in range(9)) for w in BASE)
    )


def images(words):
    return {tuple(sorted(g[w] for w in words)) for g in ACTIONS}


def layouts():
    # A rotation puts the first cell at zero. Permuting rows and columns
    # makes each of the 5040 labelled codes occur in this anchored sample.
    seen = set()
    for tail in permutations(range(1, 9)):
        order = (0, *tail)
        words = labelled(order)
        if words in seen:
            continue
        orbit = images(words)
        seen.update(orbit)
        yield order, words, orbit
    assert len(seen) == 5040


@cache
def patterns(classes):
    """List the assignment patterns for rank-three binary cuts up to vertex order.

    Four vertices are necessary. One can be fixed, in which case multiply all
    the variable bits by the same chosen reference sign. The four singleton
    masks sum to zero. Each edge occurs in two of them, or is constant.
    """
    if len(classes) > 8:
        return set()
    assert len(classes) > 4 and 0 in classes
    allowed = set(classes) - {0}
    words = [w for w in range(512) if KEY[w] in allowed]
    found = set()
    # A simultaneous map can put the first generator at its minimum.
    for x in allowed:
        for y in words:
            if KEY[x ^ y] not in allowed:
                continue
            for z in words:
                if x & y & z:
                    continue
                if {
                    KEY[w] for w in (x, y, z, x ^ y, y ^ z, z ^ x, x ^ y ^ z)
                } == allowed:

                    def pattern(a, b, c, d):
                        return "".join(
                            str(classes.index(KEY[w]))
                            for w in (a, b, c, d, a ^ b, a ^ c, a ^ d)
                        )

                    found.add(
                        min(
                            pattern(*quad)
                            for quad in permutations((x, y, z, x ^ y ^ z))
                        )
                    )
    return found


def pair(a, b):
    return min((min(g[a], g[b]), max(g[a], g[b])) for g in ACTIONS)


def anchor(words, orbit):
    """Find an observed pair forcing every compatible support of size >=16."""
    adjacent = {}
    for image in orbit:
        for w in image:
            adjacent.setdefault(w, set()).update(image)
    for a, b in sorted(
        combinations(words, 2), key=lambda t: len(adjacent[t[0]] & adjacent[t[1]])
    ):
        pool = adjacent[a] & adjacent[b]
        extra = pool - set(words)
        if all(len(pool & adjacent[z]) < 16 for z in extra):
            return a, b, len(extra)
    raise AssertionError("missing anchor")


def weighted_witnesses():
    from sympy import Rational, simplify, sqrt

    h = 1 / sqrt(3)
    t = sqrt((sqrt(1065) - 29) / 112)
    models = [
        ((27, 54, 360, 325), (Rational(-2, 3), Rational(3, 4), 0, 0), (h, -h, -h, -h)),
        (
            (39, 312, 85, 330),
            (-1 / (8 * t), t, 1 / (7 * t), t),
            (Rational(1, 3), Rational(-1, 3), Rational(1, 3), 0),
        ),
    ]
    assert patterns((0, 27, 45, 119, 175)) == {
        "1112134",
        "1122234",
        "1123444",
        "1124333",
    }
    assert patterns((0, 39, 85, 63, 219)) == {"1111234", "1122314", "1123444"}
    results = set()
    for masks, first, second in models:
        for multiplier in (1, 2, 4):
            cuts = [move(m, multiplier, 0) for m in masks]
            assert all(sum((m >> j) & 1 for m in cuts) <= 2 for j in range(9))
            actual = []
            for biases, denom in ((first, 16), (second, 27)):
                assert all(-1 < b < 1 for b in biases)
                distribution = Counter()
                for state in product((0, 1), repeat=4):
                    w = 0
                    weight = Rational(denom, 16)
                    for bit, mask, bias in zip(state, cuts, biases):
                        if bit:
                            w ^= mask
                        weight *= 1 + (-1) ** bit * bias
                    distribution[KEY[w]] += weight
                actual.append(
                    tuple(sorted((k, simplify(v)) for k, v in distribution.items()))
                )
            results.add(tuple(actual))
    assert len(results) == 6
    return results


def census(export):
    classes = Counter()
    profiles = Counter()
    readings = set()
    positive = set()
    extras = Counter()
    rows = []
    for p, S, orbit in layouts():
        profile = Counter(KEY[w] for w in S)
        alphabet = tuple(sorted(profile))
        classes[alphabet] += 1
        profiles[tuple(sorted(profile.items()))] += 1
        symmetric = tuple(sorted(ACTIONS[3][w] for w in S)) == S
        assert bool(patterns(alphabet)) == symmetric == (len(alphabet) == 5)
        if symmetric:
            ternary = Counter()
            for w in S:
                ternary[KEY[w]] += {0: 3, 4: 2, 6: 1}[w.bit_count()]
            positive.add(
                (tuple(sorted(profile.items())), tuple(sorted(ternary.items())))
            )
        pairs = frozenset(pair(a, b) for a, b in combinations_with_replacement(S, 2))
        readings.add(pairs)
        # At most seven nonzero binary words could give at most 21 such pairs.
        distinct = sum(a != 0 and a != b for a, b in pairs)
        assert distinct > 21
        x, y, e = anchor(S, orbit)
        extras[e] += 1
        rows.append(
            (
                "".join(map(str, p)),
                len(orbit),
                len(alphabet),
                int(symmetric),
                len(pairs),
                distinct,
                x,
                y,
                e,
            )
        )
    assert len(rows) == len(readings) == 306
    assert Counter(r[1] for r in rows) == {3: 6, 9: 42, 18: 258}
    assert sum(r[1] for r in rows if r[3]) == 18
    assert (min(r[2] for r in rows), max(r[2] for r in rows)) == (5, 14)
    assert len(classes) == 283 and Counter(profiles.values()) == {1: 282, 2: 12}
    assert extras == {0: 294, 1: 3, 2: 6, 3: 3}
    assert positive == weighted_witnesses()
    print("306 layouts, 283 single supports, 294 single laws, 306 pair supports")
    print(
        "6 binary layouts (18/5040 indexed codes). Minimum distinct nonzero pairs",
        min(r[5] for r in rows),
    )
    print("Outside words in the selected common neighborhoods", dict(extras))
    if export:
        export.parent.mkdir(parents=True, exist_ok=True)
        export.write_text(
            "positions\torbit_size\tsingle_classes\tbinary\tpair_classes\tunequal_nonzero\ta\tb\textra\n"
            + "".join("\t".join(map(str, r)) + "\n" for r in rows)
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    census(parser.parse_args().export)
