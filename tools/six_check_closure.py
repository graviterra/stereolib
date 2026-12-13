"""Integer closure with six independent binary checks and no auxiliary sites.

Columns and syndrome are integers in [0,64). Bit j represents check j.
A word uses E for one and Z for zero, in column order. Repeated and zero
columns are allowed. The geometric realization is a separate argument.
"""

from functools import lru_cache

from contact_codes import span
from signed_ring_flow import alternatives as ordinary
from signed_ring_flow import boundary, endpoints, orient

# Even subsets of seven vertices. The seven six-subsets form a circuit.
HEAVY = tuple(127 ^ (1 << j) for j in range(7))
Q = 0b0001111  # 0123
FIRST = 0b1000111  # 0126
SECOND = 0b1001101  # 0236


def change_basis(columns):
    """Map independent missing columns to the first six-subsets in order."""
    missing = sorted(set(range(1, 64)) - set(columns))
    source = []
    for x in missing:
        if x not in span(source):
            source.append(x)
    rank = len(source)
    for j in range(6):
        if 1 << j not in span(source):
            source.append(1 << j)

    target = span(HEAVY[:6])
    images = dict(zip(span(source), target, strict=True))
    absent = {images[x] for x in missing}
    # If both Q and a needed four-subset are absent at full missing
    # rank, exchange one basis vector for Q. The sum of the resulting
    # six basis vectors is that other missing subset.
    if rank == 6 and Q in absent and (FIRST in absent or SECOND in absent):
        j = 3 if FIRST in absent else 1
        source[j] = next(x for x in missing if images[x] == Q)
        images = dict(zip(span(source), target, strict=True))
        if not set(HEAVY) <= {images[x] for x in missing}:
            raise ArithmeticError("basis exchange failed")
    return rank, images


@lru_cache(maxsize=64 * 7)
def alternatives(mask, rank):
    """Two sparse vectors whose supports differ by the given column."""

    # If 0123 is absent, 0126 and 0236 force a crossing between
    # {0,1} and {2,3} whichever side contains vertex 6.
    if rank >= 4 and mask == SECOND:
        return boundary((0, 2)), boundary((3, 6))
    if mask.bit_count() != 6:
        return ordinary(endpoints(mask), 7)

    # Try the same four vertices whenever possible. Only the full
    # support case needs the last option, for the complement of {0}.
    for group in ((0, 2, 1, 3), (0, 4, 5, 6), (1, 2, 3, 4)):
        subset = sum(1 << j for j in group)
        if subset & mask == subset:
            return boundary(group), boundary(endpoints(mask ^ subset))
    raise ArithmeticError("uncovered six-subset")


def _swaps(labels, target):
    """Represent the required XOR using at most six independent columns."""
    solutions = {0: ()}
    for i, label in enumerate(labels):
        if label not in solutions:
            solutions.update(
                {x ^ label: indices + (i,) for x, indices in solutions.items()}
            )
            if len(solutions) == 64:
                break
    if len(solutions) != 64:
        raise ValueError("columns must span all six binary checks")
    return solutions[target]


def build(columns, syndrome=0):
    """Return sparse (Z,E) options and (right,left) integer coefficient pairs."""
    if type(syndrome) is not int or not 0 <= syndrome < 64:
        raise ValueError("expected a six-bit syndrome")
    if not isinstance(columns, (list, tuple)) or any(
        type(x) is not int or not 0 <= x < 64 for x in columns
    ):
        raise ValueError("expected a list of six-bit columns")
    rank, images = change_basis(columns)
    labels = [images[x] for x in columns]
    pairs = [alternatives(x, rank) for x in labels]
    target = images[syndrome]
    for z, _ in pairs:
        for j, _ in z:
            target ^= 1 << j
    for i in _swaps(labels, target):
        pairs[i] = pairs[i][::-1]
    scores = [(len(columns) + 1) ** j for j in range(6)] + [0]
    coeffs = []
    for pair in pairs:
        z, e = (sum(scores[v] * t for v, t in option) for option in pair)
        coeffs.append((z + e, z - e))
    return pairs, coeffs


def lift(columns, word, syndrome=0):
    """Produce one signing for a word satisfying the supplied checks."""

    pairs, coeffs = build(columns, syndrome)
    if not isinstance(word, str) or len(word) != len(columns) or set(word) - {"Z", "E"}:
        raise ValueError("need one E or Z per site")
    residual = syndrome
    edges = {}
    odd = set()
    signs = [1] * len(columns)
    for i, (column, letter, pair) in enumerate(zip(columns, word, pairs, strict=True)):
        if letter == "E":
            residual ^= column
        vector = pair[letter == "E"]
        if len(vector) == 2:
            edges[i] = tuple(j for j, _ in vector)
        elif vector:
            # Two equal four-entry terms cancel with opposite signs.
            if vector in odd:
                odd.remove(vector)
                signs[i] = -1
            else:
                odd.add(vector)
    if residual:
        raise ValueError("word fails the parity checks")
    demand = [0] * 7
    # Any signs work on the remaining distinct terms. Keep them positive.
    for vector in odd:
        for j, t in vector:
            demand[j] -= t
    for i, s in zip(edges, orient(list(edges.values()), demand), strict=True):
        signs[i] = s
    result = [
        (s, s if letter == "Z" else -s) for s, letter in zip(signs, word, strict=True)
    ]
    if sum(a * r + b * lft for (a, b), (r, lft) in zip(coeffs, result, strict=True)):
        raise ArithmeticError("orientation did not close")
    return result
