"""Exact parity cuts of a full table of unique even sign lifts.

Sites i use sign bits 2*i, 2*i+1 (one for negative). Supply exactly one
orientation for each even reading, in any order. In a direct linear sign
model, the returned cuts are precisely those with partial-sum magnitude
determined by parity. On abstract tables this tests only local determination
up to reversal. An odd certificate disproves real linear closure, while
absence of a certificate does not prove it.
"""

from collections.abc import Iterable
from dataclasses import dataclass
from itertools import combinations

if __package__:
    from .ring_lift_recovery import reading
else:
    from ring_lift_recovery import reading


@dataclass(frozen=True)
class OddCertificate:
    """The real half-sum of three sign rows minus the fourth gives odd_row."""

    cuts: tuple[int, int, int]
    rows: tuple[int, int, int, int]
    odd_row: int


@dataclass(frozen=True)
class ParityCuts:
    """Each unordered cut is encoded by the side containing site zero."""

    n: int
    cuts: tuple[int, ...]
    odd_certificate: OddCertificate | None


def _table(n: int, lifts: Iterable[int]) -> dict[int, int]:
    if n < 2:
        raise ValueError("At least two sites are required")
    table = {}
    for row in lifts:
        if not isinstance(row, int) or row < 0 or row.bit_length() > 2 * n:
            raise ValueError("Out-of-range sign row")
        word = reading(row, n)
        if word.bit_count() % 2 or word in table:
            raise ValueError("Expected one sign row per even reading")
        table[word] = row
    if len(table) != 1 << (n - 1):
        raise ValueError("Missing even readings")
    return table


def _classes(n: int, table: dict[int, int]) -> dict[int, tuple[int, ...]]:
    """Group unchanged sites by identical responses to each two-bit move."""
    full = (1 << n) - 1
    left_bits = {
        x: sum(((row >> (2 * i)) & 1) << i for i in range(n))
        for x, row in table.items()
    }
    classes = {}
    for i, j in combinations(range(n), 2):
        move = (1 << i) | (1 << j)
        parts = [full ^ move] if n > 2 else []
        for x, bits in left_bits.items():
            if len(parts) == n - 2:
                break
            if x & (1 << i):
                continue
            delta = bits ^ left_bits[x ^ move]
            parts = [
                piece
                for group in parts
                for piece in (group & delta, group & ~delta)
                if piece
            ]
        classes[move] = tuple(parts)
    return classes


def _accepted(side: int, full: int, classes: dict[int, tuple[int, ...]]) -> bool:
    other = full ^ side
    for move, parts in classes.items():
        selected = move & side
        if selected == 0:
            opposite = side
        elif selected == move:
            opposite = other
        else:
            continue
        if not any(opposite & part == opposite for part in parts):
            return False
    return True


def _diagonal(
    n: int, table: dict[int, int], cuts: tuple[int, ...]
) -> OddCertificate | None:
    full = (1 << n) - 1
    known = set(cuts)
    for a, b in combinations(cuts, 2):
        diagonal = full ^ a ^ b
        if diagonal not in known or not (a & ~b and b & ~a and full & ~(a | b)):
            continue
        # Orient by the fourth corner, which has no changed reading.
        i, j, k, h = (mask & -mask for mask in (a & b, a & ~b, b & ~a, full & ~(a | b)))
        pin = 1 << (2 * (h.bit_length() - 1))
        arm_mask = (1 << (2 * n)) - 1

        def oriented(word, pin=pin, arm_mask=arm_mask):
            row = table[word]
            return row ^ arm_mask if row & pin else row

        rows = oriented(0), oriented(i | j), oriented(i | k), oriented(j | k)
        odd = 0
        for index in range(2 * n):
            s, t, u, v = (1 - 2 * ((row >> index) & 1) for row in rows)
            twice = s + t + u - v
            if abs(twice) != 2:
                raise ArithmeticError("Expected a sign in every half-sum coordinate")
            odd |= (twice < 0) << index
        if reading(odd, n) != i:
            raise ArithmeticError("Expected a single changed reading")
        return OddCertificate((a, b, diagonal), rows, odd)
    return None


def parity_cuts(n: int, lifts: Iterable[int]) -> ParityCuts:
    """Test all cuts without floating-point entropy or scalar coefficients."""
    table = _table(n, lifts)
    classes = _classes(n, table)
    full = (1 << n) - 1
    cuts = tuple(side for side in range(1, full, 2) if _accepted(side, full, classes))
    return ParityCuts(n, cuts, _diagonal(n, table, cuts))


@dataclass(frozen=True)
class CutFactor:
    """Incident blocks of original sites and all sign rows in that order.

    Singleton blocks keep their original sign pair. Complementary internal
    blocks match by opposite pairs. Each block is an integer site mask.
    """

    blocks: tuple[int, ...]
    rows: tuple[int, ...]


def factor_signs(n: int, lifts: Iterable[int]) -> tuple[CutFactor, ...]:
    """Contract the strong-cut tree of a direct realization with n >= 3.

    The input must be a genuine direct sign table, as for parity_cuts.
    The consistency tests here do not certify this promise.
    """
    if n < 3:
        raise ValueError("The strong-cut tree needs at least three sites")
    table = _table(n, lifts)
    split = parity_cuts(n, table.values())
    if split.odd_certificate is not None:
        raise ValueError("The sign table has an odd half-sum certificate")
    full = (1 << n) - 1
    # Root at site zero. A strong shore away from the root is compatible
    # with all other shores, hence nested with or disjoint from each of them.
    shores = [full ^ side for side in split.cuts]
    strong = sorted(
        (a for a in shores if not any(a & b and a & ~b and b & ~a for b in shores)),
        key=lambda a: (a.bit_count(), a),
    )
    children = {a: [] for a in strong}
    for i, a in enumerate(strong[:-1]):
        parent = next(b for b in strong[i + 1 :] if a & b == a)
        children[parent].append(a)

    def marker(block, x, row):
        if block.bit_count() == 1:
            return (row >> (2 * (block.bit_length() - 1))) & 3
        # Choose a common reference outside the shore for each parity,
        # pinning site zero's first arm. Local determination makes this
        # an orientation convention for the two components at that parity.
        shore = full ^ block if block & 1 else block
        inside = x & shore
        parity = inside.bit_count() & 1
        reference = table[inside | parity]
        arm = 2 * ((shore & -shore).bit_length() - 1)
        sign = ((row ^ reference) >> arm ^ reference ^ block) & 1
        return sign | ((sign ^ parity) << 1)

    factors = []
    for a in strong:
        if not children[a]:
            continue
        blocks = tuple(sorted([*children[a], full ^ a]))
        d = len(blocks)
        projected = set()
        for x, row in table.items():
            local = sum(
                marker(block, x, row) << (2 * j) for j, block in enumerate(blocks)
            )
            projected.add(local)
            projected.add(local ^ ((1 << (2 * d)) - 1))
        _table(d, (s for s in projected if not s & 1))
        factors.append(CutFactor(blocks, tuple(sorted(projected))))
    return tuple(factors)
