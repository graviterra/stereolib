"""Count indexed tetrahedral hand assignments with affine equations over GF(2).

Use the ordered pendant pairs and C/O/S ring domain of heterocycle_ring_recovery.
A complete indexed word can contain R, S, r, s and None (observed absence).
A question mark omits an observation. Rotations and reflections are not quotiented.
"""

from collections.abc import Iterable, Sequence
from dataclasses import dataclass
from typing import TypeAlias

from heterocycle_ring_recovery import DUPLICATE, _combine, _letter, _sites

Pendant: TypeAlias = int | tuple["Pendant", ...]
Site: TypeAlias = int | Sequence[Pendant]
Equations: TypeAlias = Iterable[tuple[Iterable[int], int]]


@dataclass(frozen=True)
class Solution:
    """Exact indexed count and at most the requested number of '.01' witnesses."""

    count: int
    examples: tuple[str, ...]


# Bit zero is the constant. Bit j+1 is the coefficient of active hand j.
# Each row is an expression constrained to equal zero. Distinct highest
# variable bits are pivots; 1 alone denotes inconsistency.
def _adjoin(basis, row):
    while row > 1:
        pivot = row.bit_length() - 1
        if pivot not in basis:
            return {**basis, pivot: row}
        row ^= basis[pivot]
    return None if row else basis


def _walks(zs, sides, focus, step):
    n = len(zs)
    key = DUPLICATE
    table = {}
    for t in range(step * (1 - n), step * n, step):
        j = (focus + t) % n
        table[t] = key
        key = _combine(zs[j], [key, *sides[j]])
    return table


def _conditions(zs, sides, hand, i, target):
    """Yield alternative conjunctions of affine equations for one observed site."""
    n = len(zs)
    left, right = (_walks(zs, sides, i, step) for step in (1, -1))
    a, b = sides[i]
    if left[0] != right[0]:
        if target in ("R", "S"):
            primary = hand[i] ^ (_letter((left[0], right[0], a, b), False) == "R")
            yield (primary ^ (target == "R"),)
        return

    # An R indicator is a hand bit plus an offset from the actual rooted
    # four-ligand order. Reversing two equally ranked ring arms flips it.
    keys = ((left[0], True), (right[0], False), (a, False), (b, False))
    focus_r = hand[i] ^ (_letter(keys, False) == "R")
    ref = None
    equalities = {}
    for d in range(1, n):
        j, k = (i + d) % n, (i - d) % n
        if not hand[j]:
            continue
        plus = hand[j] ^ (_letter((left[d], right[d], *sides[j]), False) == "R")
        minus = hand[k] ^ (_letter((left[-d], right[-d], *sides[k]), False) == "R")
        if ref is None:
            ref = plus, minus
            continue
        # A Rule 4b decision occurs iff the two like/unlike comparisons differ.
        differs = plus ^ minus ^ ref[0] ^ ref[1]
        previous = equalities
        equalities = _adjoin(previous, differs)
        if equalities is not previous and target in ("R", "S"):
            positive = 1 ^ plus ^ ref[0]
            yield (
                *previous.values(),
                differs ^ 1,
                focus_r ^ positive ^ (target == "R"),
            )
        if equalities is None:
            return

    if ref is None:
        if target is None:
            yield ()
        return
    ref_diff = ref[0] ^ ref[1]
    if target is None:
        yield (*equalities.values(), ref_diff)
    elif target in ("r", "s"):
        yield (*equalities.values(), 1 ^ ref_diff, focus_r ^ ref[0] ^ (target == "r"))


def _examples(basis, hand, limit):
    free = [v for v in hand if v and v.bit_length() - 1 not in basis]
    pivots = sorted(basis.items())
    for index in range(min(limit, 1 << len(free))):
        bits = 1  # set the affine constant
        for j, mask in enumerate(free):
            if index & (1 << j):
                bits |= mask
        for pivot, row in pivots:
            if (row & bits).bit_count() % 2:
                bits |= 1 << pivot
        yield "".join("." if not mask else str(int(bool(bits & mask))) for mask in hand)


def _external_equations(equations, hand):
    rows = []
    for indices, rhs in equations:
        if type(rhs) not in (int, bool) or rhs not in (0, 1):
            raise ValueError("An XOR right-hand side must be zero or one")
        row = int(rhs)
        for i in indices:
            if type(i) is not int or not 0 <= i < len(hand) or not hand[i]:
                raise ValueError("An XOR term must refer to an active physical site")
            row ^= hand[i]
        rows.append(row)
    return rows


def _search(sites, target, limit, equations, first_only):
    if type(limit) is not int or limit < 0:
        raise ValueError("Expected a nonnegative integer example limit")
    zs, sides = _sites(sites)
    target = tuple(target)
    if len(target) != len(zs) or any(
        v not in ("?", "R", "S", "r", "s", None) for v in target
    ):
        raise ValueError("Expected one descriptor, None or '?' per physical site")
    hand = []
    dimension = 0
    for pair in sides:
        if pair and pair[0] != pair[1]:
            dimension += 1
            hand.append(1 << dimension)
        else:
            hand.append(0)

    basis = {}
    for row in _external_equations(equations, hand):
        basis = _adjoin(basis, row)
        if basis is None:
            return Solution(0, ())
    constraints = []
    for i, observed in enumerate(target):
        if observed == "?":
            continue
        if not hand[i]:
            if observed is not None:
                return Solution(0, ())
            continue
        alternatives = tuple(_conditions(zs, sides, hand, i, observed))
        if not alternatives:
            return Solution(0, ())
        constraints.append(alternatives)
    constraints.sort(key=len)
    total = 0
    examples = []
    work = [(0, basis)]
    while work:
        depth, basis = work.pop()
        if depth == len(constraints):
            if first_only:
                return Solution(1, ())
            total += 1 << (dimension - len(basis))
            if len(examples) < limit:
                examples.extend(_examples(basis, hand, limit - len(examples)))
            continue
        for conjunction in constraints[depth]:
            child = basis
            for row in conjunction:
                child = _adjoin(child, row)
                if child is None:
                    break
            if child is not None:
                work.append((depth + 1, child))
    return Solution(total, tuple(examples))


def solve(
    sites: Iterable[Site],
    target: Iterable[str | None],
    *,
    limit: int = 0,
    equations: Equations = (),
) -> Solution:
    """Count indexed words and return up to limit examples in the supplied frame.

    Each optional equation (indices, rhs) sets the XOR of those zero-based
    active physical site hands to rhs. Repeated indices cancel. Branches on
    the first deciding Rule 4b comparison are disjoint. The number of
    compatible branch combinations can be exponential.
    """
    return _search(sites, target, limit, equations, False)


def possible(
    sites: Iterable[Site], target: Iterable[str | None], *, equations: Equations = ()
) -> bool:
    """Decide whether any index-matched hand word exists, stopping at the first feasible leaf."""
    return bool(_search(sites, target, 0, equations, True).count)


def count(
    sites: Iterable[Site], target: Iterable[str | None], *, equations: Equations = ()
) -> int:
    """Count all indexed hand words consistent with the observations and XORs."""
    return solve(sites, target, equations=equations).count
