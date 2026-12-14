"""First denominator test for paired sign tables, including branching obstructions.

A one in a sign row denotes a negative arm. Bits 2*i, 2*i+1 form site i.
Readings are pair XORs. For each even reading the input provides one row
up to reversal. This module needs neither real closure nor a list of equations.
"""

from collections.abc import Callable, Iterable
from dataclasses import dataclass
from itertools import combinations

if __package__:
    from .ring_lift_recovery import reading
else:
    from ring_lift_recovery import reading


@dataclass(frozen=True)
class OddHalf:
    """With the listed orientations, sum(base-row)/4 is the stated odd point."""

    rows: tuple[int, ...]
    point: tuple[int, ...]
    tests: int


@dataclass(frozen=True)
class Centers:
    """The affine space of good centers, with a mod-eight equation at origin."""

    origin: int
    directions: tuple[int, ...]
    equation: tuple[int, ...]


def _even(free, n):
    return free | ((free.bit_count() & 1) << (n - 1))


def _check_row(n, row):
    if type(row) is not int or row < 0 or row.bit_length() > 2 * n:
        raise ValueError("Expected a sign mask of the specified width")
    if row.bit_count() & 1:
        raise ValueError("Expected even readings")
    return row ^ ((1 << (2 * n)) - 1 if row & 1 else 0)


def _first(n, row):
    return sum((row >> (2 * i) & 1) << i for i in range(n))


def _odd_point(n, support, count):
    # Pinning the first arm kills the all-ones ambiguity in a gauge.
    rows = tuple(sorted(support))
    if not rows or len(rows) % 2:
        raise ArithmeticError("Expected a nonempty even relation")
    sums = [
        sum(((r >> i) & 1) - (rows[0] >> i & 1) for r in rows) for i in range(2 * n)
    ]
    if any(x % 2 for x in sums) or sum(sums) % 4 != 2:
        raise ArithmeticError("Expected an odd half of an integral relation")
    return OddHalf(rows, tuple(x // 2 for x in sums), count)


class _System:
    """Eliminate affine constraints on the free n-1 center coordinates."""

    def __init__(self, n):
        self.n = n
        self.pivots = {}
        self.count = 0

    def center(self):
        return _even(sum(b << p for p, (_, b, _) in self.pivots.items()), self.n)

    def add(self, rows):
        self.count += 1
        g = b = 0
        for row in rows:
            g ^= _first(self.n, row)
            b ^= row.bit_count() // 2 & 1
        # r dot g = b + weight(g) mod two. Last bit of r is redundant.
        b ^= g.bit_count() & 1
        high = 1 << (self.n - 1)
        a = (g & (high - 1)) ^ ((high - 1) if g & high else 0)
        support = frozenset(rows)
        for p, (v, c, y) in self.pivots.items():
            if a >> p & 1:
                a, b, support = a ^ v, b ^ c, support ^ y
        if not a:
            return _odd_point(self.n, support, self.count) if b else None
        p = (a & -a).bit_length() - 1
        for q, (v, c, y) in self.pivots.items():
            if v >> p & 1:
                self.pivots[q] = (v ^ a, c ^ b, y ^ support)
        self.pivots[p] = a, b, support
        return None

    def directions(self):
        for i in range(self.n - 1):
            if i not in self.pivots:
                yield _even(
                    (1 << i)
                    | sum(((v >> i) & 1) << p for p, (v, _, _) in self.pivots.items()),
                    self.n,
                )


def equation_at(n: int, table: dict[int, int], center: int) -> tuple[int, ...]:
    """Build a candidate from the n-1 neighbors toggling the last site."""
    if center < 0 or center >= 1 << n or center.bit_count() % 2:
        raise ValueError("Expected an even n-bit center")
    coeff = []
    for i in range(n):
        a = 1
        if i < n - 1:
            change = (1 << i) | (1 << (n - 1))
            row = table[center ^ change]
            a = 1 if (row >> (2 * i) ^ row >> (2 * n - 2)) & 1 else -1
        coeff.extend((a, a if center >> i & 1 else -a))
    return tuple(coeff)


def centers(n: int, signs: Iterable[int]) -> Centers | OddHalf:
    """Test whether all sign rows admit an all-odd equation modulo eight.

    A pass decides only the first denominator. It does not certify an
    all-odd equation over the integers. Failure returns an exact odd point.
    """
    if type(n) is not int or n < 2:
        raise ValueError("At least two sites required")
    table = {}
    for r in signs:
        row = _check_row(n, r)
        word = reading(row, n)
        if table.setdefault(word, row) != row:
            raise ValueError("Two different lifts of one reading")
    size = 1 << (n - 1)
    if len(table) != size:
        raise ValueError("Missing even readings")
    system = _System(n)
    for x in range(1, size):
        low = x & -x
        if low == x:
            continue
        failure = system.add(tuple(table[_even(t, n)] for t in (0, low, x ^ low, x)))
        if failure:
            return failure
    c = system.center()
    return Centers(c, tuple(system.directions()), equation_at(n, table, c))


def branch_witness(
    n: int, ask: Callable[[int], int], arms: tuple[int, int, int]
) -> OddHalf:
    """Three arms agree up to switches. Probe at most 4*(t+1) readings.

    t is binary excess, not needed as input. The oracle is assumed to give
    one signing per even reading up to reversal. The output uses only rows
    actually queried and independently certifies its odd coordinate sum.
    """
    if type(n) is not int or n < 3:
        raise ValueError("At least three sites required")
    if len(arms) != 3 or any(type(a) is not int or not 0 <= a < 2 * n for a in arms):
        raise ValueError("Expected three arm positions")
    sites = tuple(a // 2 for a in arms)
    if len(set(sites)) != 3:
        raise ValueError("Arms must lie on distinct sites")
    mask = sum(1 << a for a in arms)
    changes = [0] + [(1 << i) | (1 << j) for i, j in combinations(sites, 2)]
    system = _System(n)
    ratios = None
    for _ in range(n):
        center = system.center()
        before = len(system.pivots)
        rows = []
        for delta in changes:
            x = center ^ delta
            row = _check_row(n, ask(x))
            if reading(row, n) != x:
                raise ValueError("Oracle returned a different reading")
            pattern = min(row & mask, (~row) & mask)
            if ratios is not None and ratios != pattern:
                raise ValueError("The proposed branch separates on a queried row")
            ratios = pattern
            rows.append(row)
        failure = system.add(rows)
        if failure:
            return failure
        if len(system.pivots) == before:
            raise ArithmeticError("Branch did not exclude the current center")
    raise ArithmeticError("Exceeded the dimension bound")
