"""Test all-odd equations modulo eight for a table of endpoint signings.

Bit one means negative. Adjacent pairs (2*i, 2*i+1) are read by XOR.
There can be several signings per reading. Reversals are implicit.
See docs/papers/ring-motion-manuscript/singleton-dual.tex.
"""

from collections.abc import Iterable
from dataclasses import dataclass


def _dot(x, y):
    return (x & y).bit_count() & 1


def _split(rows, image):
    """Return a section of the image and lifts spanning its kernel."""
    section = {}
    kernel = []
    for row in rows:
        x = image(row)
        for p, (mask, lift) in section.items():
            if p & x:
                x ^= mask
                row ^= lift
        if not x:
            if row:
                kernel.append(row)
            continue
        pivot = x & -x
        for p, (mask, lift) in section.items():
            if mask & pivot:
                section[p] = (mask ^ x, lift ^ row)
        section[pivot] = (x, row)
    return tuple(section[p][1] for p in sorted(section)), kernel


def _pairings(row, basis):
    return sum(_dot(v, row) << i for i, v in enumerate(basis))


def _linear_form(points, dimension):
    """Solve for the linear form matching b dot g on the given images."""

    def target(x):
        return _dot(x, x >> dimension)

    points = (2 * x + target(x) for x in sorted(points))
    section, kernel = _split(points, lambda v: v >> 1)
    if kernel:
        return None
    if len(section) != 2 * dimension:
        raise ArithmeticError("Projected points must span the quotient")
    return sum((row & 1) << i for i, row in enumerate(section))


@dataclass(frozen=True)
class EndpointTest:
    """An obstruction in the neutral space or a reduced quadratic test.

    A nonempty conflict contains two neutral changes with odd intersection.
    Otherwise points encode (b,g) with the low t bits storing b. When present,
    form is the unique mask whose binary dot product with each point is b.g.
    """

    excess: int
    origin: int
    conflict: tuple[int, ...]
    points: tuple[int, ...]
    form: int | None

    @property
    def passed(self) -> bool:
        return self.form is not None


def analyze(sites: int, signs: Iterable[int]) -> EndpointTest:
    """Test a full table of even readings without assuming uniqueness."""
    if type(sites) is not int or sites < 1:
        raise ValueError("Expected a positive number of endpoint pairs")
    full = (1 << (2 * sites)) - 1
    first = full // 3

    def reading(v):
        return (v ^ (v >> 1)) & first

    table = set()
    for row in signs:
        if type(row) is not int or not 0 <= row <= full or row.bit_count() & 1:
            raise ValueError("Expected a sign mask of this width with even parity")
        table.add(min(row, row ^ full))
    if len({reading(v) for v in table}) != 1 << (sites - 1):
        raise ValueError("Every even reading must occur")
    origin = min(table)
    directions = [row ^ origin for row in sorted(table)]
    # Pinned differences keep the reversal out of the gauge basis.
    basis, _ = _split(directions, lambda v: v)
    _, gauges = _split(basis, reading)
    t = len(gauges)

    def charge(row):
        return _pairings(row, gauges)

    dual, neutral = _split((*basis, full), charge)
    for i, v in enumerate(neutral):
        for u in neutral[:i]:
            if _dot(v, u):
                return EndpointTest(t, origin, (u, v), (), None)
    if len(dual) != t or len(neutral) != sites:
        raise ArithmeticError("Wrong dimensions for full endpoint coverage")
    lifts = []
    for v in dual:
        for j, u in enumerate(lifts):
            if _dot(v, u):
                v ^= gauges[j]
        lifts.append(v)

    points = {charge(v) | (_pairings(v, lifts) << t) for v in directions}
    form = _linear_form(points, t)
    return EndpointTest(t, origin, (), tuple(sorted(points)), form)
