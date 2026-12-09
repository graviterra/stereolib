"""Replay Eisermann's 8_17 orientation test via Gauss words and a braid action."""
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))

from knot_meridian_colourings import _tables, count_meridian_colourings

# Knot Atlas, https://katlas.org/wiki/8_17, Out[9], credit to Thomas Gittings.
BRAID = (-1, -1, 2, -1, 2, -1, 2, 2)
# Follow the oriented three-strand braid closure once. Each crossing ID below
# is its position in the braid word (starting at one).
EVENTS = (
    (1, False, -1), (2, True, -1), (4, False, -1), (5, True, 1),
    (7, False, 1), (8, True, 1), (3, False, 1), (4, True, -1),
    (6, False, -1), (7, True, 1), (8, False, 1), (1, True, -1),
    (2, False, -1), (3, True, 1), (5, False, 1), (6, True, -1),
)


def by_closed_braid(word):
    """Check every assignment to 3 top strands with the first colour fixed.

    This path does not use Gauss words, arc-propagation planning, or the
    centralizer orbit shortcut. Count the tuples fixed by the braid action.
    """
    positive, negative, x, _ = _tables()
    n = len(positive)
    last = np.arange(n, dtype=np.int16)
    total = 0
    for k in range(n):
        strands = [x, k, last]
        for s in word:
            i = abs(s) - 1
            a, b = strands[i:i + 2]
            strands[i:i + 2] = (
                (positive[a, b], a) if s > 0 else (b, negative[b, a])
            )
        total += int(np.count_nonzero(
            (strands[0] == x) & (strands[1] == k) & (strands[2] == last)
        ))
    return total


def main():
    forward, inverse, _, orbits = _tables()
    n = len(forward)
    assert n == 720 and sum(weight for _, weight in orbits) == n
    assert np.array_equal(forward.diagonal(), np.arange(n))
    assert np.all(inverse[np.arange(n)[:, None], forward] == np.arange(n))
    count = count_meridian_colourings
    assert count(()) == count(((0, True, 1), (0, False, 1))) == 1
    assert count(EVENTS) == by_closed_braid(BRAID) == 1
    # Turn the whole braid diagram through 180 degrees in its plane, which
    # reverses strand traversal and sends generator i on 3 strands to 3-i.
    reverse_braid = tuple((1 if s > 0 else -1) * (3 - abs(s)) for s in reversed(BRAID))
    reverse = EVENTS[::-1]
    assert count(reverse) == by_closed_braid(reverse_braid) == 23
    mirror = tuple((i, not over, -s) for i, over, s in EVENTS)
    assert count(mirror) == 23 and count(reversed(mirror)) == 1
    for k in range(len(reverse)):
        assert count(reverse[k:] + reverse[:k]) == 23
    renamed = tuple((f"crossing-{3*i}", over, s) for i, over, s in reverse)
    for curl in (-1, 1):
        assert count((*renamed, ("extra", False, curl), ("extra", True, curl))) == 23
    # The normal form of the word or of the presentation is not assumed.
    i = 4
    assert by_closed_braid(BRAID[:i] + (2, -2) + BRAID[i:]) == 1
    for malformed in (
        ((1, False, 1),),
        ((1, True, 1), (1, True, 1)),
        ((1, False, 1), (1, True, -1)),
        ((1, 3, 1), (1, True, 1)),
        ((1, False, 0), (1, True, 0)),
        ((1, False, 1.0), (1, True, 1.0)),
    ):
        try:
            count(malformed)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted malformed word {malformed}")
    print("M11 meridian colourings of 8_17 and its reverse: 1 and 23; "
          "both reproduced by enumerating all 720² braid colour pairs")


if __name__ == "__main__":
    main()
