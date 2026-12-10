#!/usr/bin/env python3
"""Replay order-preserving side-group replacement and uniform CH2 insertion."""

from itertools import product
from random import Random

from check_halocycloalkane_priority import letters, molecule
from halocycloalkane_priority import assignments

OCCUPIED = (6, 7, 8, 9, 16, 17, 35, 53)


def virtual_labels(colors, hands):
    """Compare finite rooted paths for abstract colors. Zero is methylene.

    The two real-carbon ligands outrank a terminal duplicate. Every occupied
    virtual color has halogen-like local parity, including at the last donor.
    """
    n = len(colors)

    def side(j, step, length):
        return tuple(colors[(j + d * step) % n] for d in range(1, length + 1))

    def letter(j, pos):
        return "R" if hands[j] != pos else "S"

    def donor(j, step, distance):
        # The outgoing path reaches the terminal root duplicate after n-d steps.
        # Compare real carbons until then. If still tied, the inward path wins.
        length = n - distance - 1
        plus, minus = side(j, 1, length), side(j, -1, length)
        return letter(j, plus > minus if plus != minus else step == -1)

    out = []
    for i, hand in enumerate(hands):
        if hand is None:
            out.append(None)
            continue
        plus, minus = side(i, 1, n - 1), side(i, -1, n - 1)
        if plus != minus:
            out.append(letter(i, plus > minus))
            continue
        streams = []
        for step in (1, -1):
            streams.append(
                [
                    donor(j, step, d)
                    for d in range(1, n)
                    if hands[j := (i + step * d) % n] is not None
                ]
            )
        a, b = streams
        if a:
            lhs = [x == a[0] for x in a]
            rhs = [x == b[0] for x in b]
            if lhs != rhs:
                out.append(letter(i, lhs > rhs))
                continue
            if a[0] != b[0]:
                out.append(letter(i, a[0] == "R").lower())
                continue
        out.append(None)
    return tuple(out)


def rank_colors(z):
    mapping = {v: i for i, v in enumerate(sorted(set(z) - {1}), 1)}
    return tuple(mapping.get(v, 0) for v in z)


def check(z, hands, *, stride=1, molecular=False):
    colors = rank_colors(z)
    target = virtual_labels(colors, hands)
    spaced = tuple(v for x in z for v in (x,) + (1,) * (stride - 1))
    frame = tuple(v for h in hands for v in (h,) + (None,) * (stride - 1))
    expected = tuple(v for label in target for v in (label,) + (None,) * (stride - 1))
    got = tuple(r.descriptor for r in assignments(spaced, frame))
    assert got == expected, (z, hands, stride, got, expected)
    if molecular:
        actual = tuple(letters(molecule(spaced, frame), range(len(spaced))))
        assert actual == expected, (z, hands, stride, actual, expected)
        # Reflection reverses the cyclic frame, so each transported hand flips.
        reflected = tuple(None if x is None else not x for x in reversed(frame))
        assert (
            tuple(r.descriptor for r in assignments(spaced[::-1], reflected))
            == expected[::-1]
        )
        # A physical mirror complements all local hands without renumbering.
        mirror = tuple(None if x is None else not x for x in frame)
        mirrored = tuple(letters(molecule(spaced, mirror), range(len(spaced))))
        expected_mirror = tuple({"R": "S", "S": "R"}.get(v, v) for v in expected)
        assert mirrored == expected_mirror, (spaced, frame, mirrored, expected_mirror)
    return target


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    cases = controls = 0
    rng = Random(7127)
    states = ((1, None), (6, False), (6, True), (17, False), (17, True))
    for n in range(3, 6):
        for word in product(states, repeat=n):
            z, h = zip(*word)
            for stride in (1, 2, 3):
                molecular = rng.randrange(100) == 0
                check(z, h, stride=stride, molecular=molecular)
                cases += 1
                controls += molecular
    # All eight occupied ranks, including cases whose tied directions consult
    # auxiliary descriptors. Four physical halogens cannot encode eight ranks.
    for n in (8, 9, 12, 16, 17, 24):
        for k in range(16):
            z = list(OCCUPIED) + rng.choices((1, *OCCUPIED), k=n - 8)
            rng.shuffle(z)
            if k % 2:
                for i in range(1, (n + 1) // 2):
                    z[-i] = z[i]
            h = tuple(None if x == 1 else rng.choice((False, True)) for x in z)
            for stride in (1, 3):
                check(z, h, stride=stride, molecular=True)
                cases += 1
                controls += 1

    # Unequal gaps cannot in general be erased. Both counterexample words
    # have identical hands and occupied colours after deleting methylenes.
    sparse = check((6, 1, 6, 6), (False, None, False, False), molecular=True)
    compact = check((6, 6, 6), (False,) * 3, molecular=True)
    assert sparse == ("S", None, "R", "s") and compact == ("s",) * 3
    print(
        f"{cases} projection comparisons and {2 * (controls + 2)} RDKit molecular controls passed."
    )


if __name__ == "__main__":
    main()
