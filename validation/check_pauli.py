"""Independent finite checks of the acene Pauli setting. Run with Python 3.10+.

Each state is an oriented product of normalized singlets. We multiply
Gaussian integer determinants and keep the common squared denominator
separately. Full column rank modulo 65537 implies full rank over the reals.
The calculation consumes no Lean tables or external data.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations

PRIME = 65537
Gaussian = tuple[int, int]
ZERO, ONE, I = (0, 0), (1, 0), (0, 1)
# Bras in order Z, X, Y. The first Y row has eigenvalue -1.
BRAS = (
    ((ONE, ZERO), (ZERO, ONE)),
    ((ONE, ONE), ((-1, 0), ONE)),
    ((ONE, I), (I, ONE)),
)


def multiply(a: Gaussian, b: Gaussian) -> Gaussian:
    x, y = a
    u, v = b
    return x * u - y * v, x * v + y * u


def determinant(left: int, right: int, bits: int) -> Gaussian:
    a, b = BRAS[left][bits >> 1]
    c, d = BRAS[right][bits & 1]
    x, y = multiply(a, d)
    u, v = multiply(b, c)
    return x - u, y - v


def mates(h: int, rung: int) -> list[int]:
    """The common rung, with both wings skipping its position."""
    match = [rung] * (2 * h + 1)
    for i in range(h):
        j = i + int(i >= rung)
        match[j], match[h + 1 + i] = h + 1 + i, j
    return match


def chart(h: int, vertical: bool):
    right = [(j, 0) for j in range(h + 1)] + [(i, 1) for i in range(h)]
    left = [(j, 1) for j in range(h + 1)] + [(i + 1, 0) for i in range(h)]
    if vertical:
        right = [(y, x) for x, y in right]
        left = [(y, x) for x, y in left]
    return right, left


def prepare(h: int, vertical: bool):
    right, left = chart(h, vertical)
    r = [(y - x) % 3 for x, y in right]
    l = [(y - x - 1) % 3 for x, y in left]
    denom = 1 << (len(right) + sum(p != 0 for p in r + l))
    poles, states = [], []
    for rung in range(h + 1):
        north, edges = set(), []
        for i, j in enumerate(mates(h, rung)):
            x, y = right[i]
            if left[j] == (x, y + 1):
                north.add(i)
            table = [determinant(l[j], r[i], bits) for bits in range(4)]
            edges.append((i, len(r) + j, table))
        poles.append(north)
        states.append(edges)
    return denom, poles, states


def amplitude(edges, word: int) -> Gaussian:
    value = ONE
    for i, j, table in edges:
        bits = 2 * ((word >> j) & 1) + ((word >> i) & 1)
        value = multiply(value, table[bits])
        if value == ZERO:
            break
    return value


def insert(row: list[int], pivots: dict[int, list[int]]) -> None:
    """Add an independent operator row to a streaming echelon basis."""
    for k in range(len(row)):
        entry = row[k] % PRIME
        if entry == 0:
            continue
        if k not in pivots:
            inv = pow(entry, -1, PRIME)
            pivots[k] = [(x * inv) % PRIME for x in row]
            return
        row = [(x - entry * y) % PRIME for x, y in zip(row, pivots[k])]


def check_pair(counts: Counter, denom: int, gap: int, d: int) -> None:
    # For each bright outcome divide its two intensities and the real
    # and imaginary interference coordinates by the common intensity.
    w = max(a for a, _, _, _ in counts)
    weights = {}
    for key, count in counts.items():
        if not any(key):
            continue
        normalized = tuple(Fraction(x, w) for x in key)
        weights[normalized] = Fraction(count * w, denom)
    if d <= 0 or d % 2:
        raise ValueError(f"unexpected displacement {d}")
    affinity = Fraction(1, 2 ** (d // 2))
    overlap = Fraction(1, 4**gap)
    expected = {
        (1, 0, 0, 0): 1 - affinity,
        (0, 1, 0, 0): 1 - affinity,
        (1, 1, 1, 0): affinity / 4 + overlap / 2,
        (1, 1, -1, 0): affinity / 4 - overlap / 2,
        (1, 1, 0, 1): affinity / 4,
        (1, 1, 0, -1): affinity / 4,
    }
    if weights != {k: v for k, v in expected.items() if v}:
        raise ValueError(f"histogram mismatch {weights} for gap {gap}, d={d}")
    tv = sum(abs(y) * count for (_, _, _, y), count in counts.items())
    if Fraction(tv, denom) != affinity / 2:
        raise ValueError("wrong total variation for the two phase signs")


def check(h: int, vertical: bool) -> None:
    denom, poles, states = prepare(h, vertical)
    n = len(states)
    words = 1 << (4 * h + 2)
    masses = [0] * n
    histograms = {pair: Counter() for pair in combinations(range(n), 2)}
    pivots = {}
    for word in range(words):
        values = [amplitude(edges, word) for edges in states]
        row = [u * u + v * v for u, v in values]
        for i, value in enumerate(row):
            masses[i] += value
        for (i, j), counts in histograms.items():
            u, v = values[i]
            x, y = multiply((u, -v), values[j])
            counts[row[i], row[j], x, y] += 1
            row.extend((x, y))
        if len(pivots) < n * n:
            insert(row, pivots)
    if masses != [denom] * n or len(pivots) != n * n:
        raise ValueError(f"normalization or rank mismatch for {h=}, {vertical=}")
    for (i, j), counts in histograms.items():
        d = len(poles[i] ^ poles[j])
        check_pair(counts, denom, j - i, d)
    orientation = "vertical" if vertical else "horizontal"
    print(f"{h} rings {orientation}  {words} outcomes  "
          f"{len(histograms)} pairs  rank {len(pivots)}")


if __name__ == "__main__":
    for rings in (1, 2, 3):
        for swap in (False, True):
            check(rings, swap)
