"""Exact per-site tetrahedral descriptor possibilities for partially specified carbon monocycles."""

from collections import Counter

from branched_cycloalkane_stereo import (
    DUPLICATE,
    _combine,
    _letter,
    _pendant_key,
    _read_ring_frame,
)


class _Equations:
    """Independent XOR equations encoded as integers; bit zero is the constant term."""

    def __init__(self):
        self.rows = {}

    def reduce(self, expr):
        while expr > 1:
            pivot = expr.bit_length() - 1
            if pivot not in self.rows:
                break
            expr ^= self.rows[pivot]
        return expr

    def add_zero(self, expr):
        """Constrain expr to zero. False means contradiction and leaves rows unchanged."""
        row = self.reduce(expr)
        if row > 1:
            self.rows[row.bit_length() - 1] = row
        return row != 1

    def values(self, expr):
        r = self.reduce(expr)
        return (0, 1) if r > 1 else (r,)


def _walk(sides, i, step):
    n = len(sides)
    key = DUPLICATE
    table = {}
    for t in range(step * (1 - n), step * n, step):
        table[t] = key
        key = _combine(6, [key, *sides[(i + t) % n]])
    return table


def _events(i, sides, parity):
    """Yield (condition, alphabet, label bit) in first-true order; final condition is 1."""
    a, b = sides[i]
    if a == b:
        yield 1, None, 0
        return
    left = _walk(sides, i, 1)
    right = _walk(sides, i, -1)
    n = len(sides)
    focus = parity[i]
    if left[0] != right[0]:
        expr = focus ^ (_letter((left[0], right[0], a, b), False) == "R")
        yield 1, "SR", expr
        return

    # Uppercase R bit for a previous-direction win. A next-direction win flips it.
    ranks = ((left[0], True), (right[0], False), (a, False), (b, False))
    base = focus ^ (_letter(ranks, False) == "R")

    def auxiliary(t):
        j = (i + t) % n
        return parity[j] ^ (_letter((left[t], right[t], *sides[j]), False) == "R")

    ref = None
    for d in range(1, n):
        j = (i + d) % n
        if sides[j][0] == sides[j][1]:
            continue
        x, y = auxiliary(d), auxiliary(-d)
        if ref is None:
            ref = x, y
            continue
        unlike_plus, unlike_minus = x ^ ref[0], y ^ ref[1]
        difference = unlike_plus ^ unlike_minus
        yield difference, "SR", base ^ 1 ^ unlike_plus
    if ref is not None:
        yield ref[0] ^ ref[1], "sr", base ^ ref[0]
    yield 1, None, 0


def _counts(i, sides, parity, unknowns):
    system = _Equations()
    result = Counter()
    for condition, alphabet, label in _events(i, sides, parity):
        row = system.reduce(condition ^ 1)
        if row != 1:
            if row:
                system.add_zero(row)
            values = system.values(label)
            weight = (1 << (unknowns - len(system.rows))) // len(values)
            for bit in values:
                result[alphabet[bit] if alphabet else None] += weight
            if row:
                del system.rows[row.bit_length() - 1]
        if not system.add_zero(condition):
            break
    return dict(result)


def _frame(pairs, clockwise):
    pairs, hands = tuple(pairs), tuple(clockwise)
    if (
        len(pairs) < 3
        or len(pairs) != len(hands)
        or any(not isinstance(p, (tuple, list)) or len(p) != 2 for p in pairs)
    ):
        raise ValueError("Expected two side groups and one parity entry per ring site")
    sides = [tuple(_pendant_key(t) for t in pair) for pair in pairs]
    parity = []
    for j, ((a, b), hand) in enumerate(zip(sides, hands, strict=True)):
        if hand is not None and (type(hand) is not bool or a == b):
            raise ValueError("Only distinct-side ring sites can have boolean parities")
        parity.append(1 << (j + 1) if hand is None and a != b else int(bool(hand)))
    unknowns = sum(expr > 1 for expr in parity)
    return sides, parity, unknowns


def descriptor_counts(pairs, clockwise):
    """Count completions at each site in the (prev, next, first side, second side) frame.

    A missing parity at a distinct-side site is unknown. Equal-side sites require None.
    """
    sides, parity, unknowns = _frame(pairs, clockwise)
    return [_counts(i, sides, parity, unknowns) for i in range(len(sides))]


def attainable_descriptors(pairs, clockwise):
    """Return the support of descriptor_counts at each physical site."""
    return [frozenset(counts) for counts in descriptor_counts(pairs, clockwise)]


def count_ring_descriptors(mol):
    """Return descriptor histograms keyed by original ring atom index.

    Unspecified absolute tetrahedral geometry at a distinct-side site is unknown.
    Relative and mixture groups are outside the domain of the calculation.
    """
    ring, pairs, hands = _read_ring_frame(mol, allow_missing=True)
    return dict(zip(ring, descriptor_counts(pairs, hands), strict=True))
