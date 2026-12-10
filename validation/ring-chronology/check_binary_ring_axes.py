"""Classify F/Cl colour words using the axis criterion and replay residual cases."""

import sys
from collections import Counter
from itertools import product
from pathlib import Path

from check_halocycloalkane_priority import letters, molecule

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from halocycloalkane_priority import assignments


def residual(s, rotations, reflections):
    n = len(s)
    z = tuple(9 if c == "F" else 17 for c in s)
    found = {}
    for hand in product((False, True), repeat=n):
        out = tuple(a.descriptor for a in assignments(z, hand))
        other = found.setdefault(out, hand)
        if any(all(other[i] == hand[(a+i) % n] for i in range(n)) for a in rotations):
            continue
        if any(all(other[i] != hand[(a-i) % n] for i in range(n)) for a in reflections):
            continue
        for bits in (hand, other):
            m = molecule(z, bits)
            assert tuple(letters(m, range(n))) == out
        return True
    return False


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    expected = (0, 0, 0, 0, 0, 12, 8, 4, 2, 48)
    for n, ambiguous in enumerate(expected, 3):
        known = {}
        counts = Counter()
        for symbols in product("FC", repeat=n):
            s = "".join(symbols)
            if s not in known:
                rotations = [a for a in range(n) if s[a:] + s[:a] == s]
                reflections = [a for a in range(n) if all(s[i] == s[(a-i) % n] for i in range(n))]
                axes = sum(bool(n % 2 or a % 2 == 0) for a in reflections)
                # At C8 also challenge EVERY positive verdict by exhaustive direct
                # assignment and the colour-preserving quotient, including necklaces
                # for which the theorem already supplies the answer.
                if n == 8 and axes <= 1:
                    assert not residual(s, rotations, reflections)
                result = "axis theorem" if axes <= 1 else (
                    "collision" if residual(s, rotations, reflections) else "directly unique")
                for word in (s, s[::-1]):
                    for a in range(n):
                        known[word[a:] + word[:a]] = result
            counts[known[s]] += 1
        assert counts["collision"] == ambiguous and sum(counts.values()) == 2**n
        assert n < 8 or not counts["directly unique"]
        print(n, dict(counts))


if __name__ == "__main__":
    main()
