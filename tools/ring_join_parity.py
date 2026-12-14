"""Parity of integer points after matching and forgetting two marker signs.

The last two columns of a side are the marker in a common convention.
Pass sign rows as bit masks with bit i set for a negative sign at arm i.
One or both antipodal representatives may be supplied. No saturation,
uniqueness or full coverage of exterior readings is assumed. The sign rows
must have constant product and both marker readings must occur.

Outputs certify the real span of matched signings projected onto their
exterior arms. A normal has all entries odd and annihilates the span.
An odd point is an integer vector in that span with odd coordinate sum.
Neither conclusion assumes that the projected table is itself closed.
"""

from collections.abc import Iterable
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, lcm

Vector = tuple[int, ...]


def _primitive(row: Vector) -> Vector:
    d = gcd(*row)
    return tuple(t // d for t in row) if d > 1 else row


def _combine(a: int, x: Vector, b: int, y: Vector) -> Vector:
    return tuple(a * i + b * j for i, j in zip(x, y, strict=True))


def _clear(x: Vector, y: Vector, p: int) -> Vector:
    return _primitive(_combine(y[p], x, -x[p], y)) if x[p] else x


def _insert(basis: dict[int, Vector], row: Vector) -> None:
    for pivot, old in basis.items():
        row = _clear(row, old, pivot)
    if not any(row):
        return
    row = _primitive(row)
    pivot = next(i for i, entry in enumerate(row) if entry % 2)
    for i, old in basis.items():
        basis[i] = _clear(old, row, pivot)
    basis[pivot] = row


def _equations(basis: dict[int, Vector], width: int):
    # Each pivot is odd and the pivot submatrix is diagonal. Thus the
    # common denominator is odd. These rows generate after inverting odds.
    scale = lcm(*(row[p] for p, row in basis.items()))
    for j in range(width):
        if j in basis:
            continue
        equation = [0] * width
        equation[j] = scale
        for p, row in basis.items():
            equation[p] = -(scale // row[p]) * row[j]
        yield tuple(equation)


def _det(x: Vector, y: Vector) -> int:
    return x[-2] * y[-1] - x[-1] * y[-2]


def _order(value: int) -> int:
    if not value:
        raise ValueError("The zero determinant has no finite order")
    return (value & -value).bit_length() - 1


@dataclass(frozen=True)
class Side:
    """An odd-point witness or all-odd normal and its marker restrictions.

    A finite height k allows every odd ratio agreeing with slope modulo
    2**(k+1). Height None for a passing side means a fixed rational ratio.
    """

    pivots: tuple[tuple[int, Vector], ...]
    units: tuple[Vector, Vector]
    normal: Vector | None = None
    odd_point: Vector | None = None
    height: int | None = None
    direction: Vector | None = None

    @property
    def slope(self) -> Fraction | None:
        if self.normal is None:
            return None
        return Fraction(self.normal[-1], self.normal[-2])

    def lift(self, r: int, s: int) -> Vector:
        """Integral lift of an arbitrary marker, always of even total sum."""
        return _combine(r, self.units[0], s, self.units[1])

    def divisible_lift(self, r: int, s: int, depth: int) -> Vector:
        """Require exterior divisibility by 2**depth, keeping exact markers."""
        if depth < 0:
            raise ValueError("Negative depth")
        width = len(self.units[0])
        target = (0,) * (width - 2) + (r, s)
        modulus = 1 << depth
        row = (0,) * width
        for p, old in self.pivots:
            if target[p]:
                multiplier = (target[p] * pow(old[p], -1, modulus)) % modulus
                row = _combine(1, row, multiplier, old)
        row = _combine(1, row, 1, self.lift(r - row[-2], s - row[-1]))
        if any(x % modulus for x in row[:-2]):
            raise ValueError("Marker residue is outside the projected lattice")
        return row


def side(width: int, signs: Iterable[int]) -> Side:
    """Compute a certificate from the full sign table or a spanning sublist."""
    if width < 4 or width % 2:
        raise ValueError("Expected an even width with a final marker pair")
    basis = {}
    representatives = {}
    parity = None
    for mask in signs:
        if type(mask) is not int or mask < 0 or mask.bit_length() > width:
            raise ValueError("Invalid sign mask")
        if parity is None:
            parity = mask.bit_count() % 2
        if mask.bit_count() % 2 != parity:
            raise ValueError("Signs do not have constant product")
        row = tuple(1 - 2 * (mask >> i & 1) for i in range(width))
        if row[-2] < 0:
            row = tuple(-x for x in row)
        representatives.setdefault(row[-1], row)
        _insert(basis, row)
    if len(representatives) != 2:
        raise ValueError("Both marker readings must occur")
    plus, minus = representatives[1], representatives[-1]
    u = tuple(t // 2 for t in _combine(1, plus, 1, minus))
    v = tuple(t // 2 for t in _combine(1, plus, -1, minus))
    pivots = tuple(basis.items())
    for vector in basis.values():
        if sum(vector) % 2:
            return Side(pivots, (u, v), odd_point=vector)
    equations = tuple(_equations(basis, width))
    normal = tuple(map(sum, zip(*equations, strict=True)))
    if len(normal) != width or not all(x % 2 for x in normal):
        raise ArithmeticError("Invalid annihilator")
    height = direction = None
    for eq in equations:
        det = _det(normal, eq)
        if det and (height is None or _order(det) < height):
            height, direction = _order(det), eq
    return Side(pivots, (u, v), normal=normal, height=height, direction=direction)


@dataclass(frozen=True)
class Join:
    """For a new failure, scaled_lifts realize marker/2**depth at the join."""

    normal: Vector | None = None
    odd_point: Vector | None = None
    depth: int = 0
    scaled_lifts: tuple[Vector, Vector] | None = None


def _failure(x: Vector, y: Vector, depth: int) -> Join:
    values = x[:-2] + y[:-2]
    denom = 1 << depth
    if x[-2:] != y[-2:] or any(v % denom for v in values):
        raise ArithmeticError("Inconsistent signed lifts")
    point = tuple(v // denom for v in values)
    if not sum(point) % 2:
        raise ArithmeticError("Expected odd sum")
    return Join(odd_point=point, depth=depth, scaled_lifts=(x, y))


def join(left: Side, right: Side) -> Join:
    """Exact compatibility test. Match equal markers, then forget both."""
    if left.odd_point is not None:
        x = left.odd_point
        return _failure(x, right.lift(*x[-2:]), 0)
    if right.odd_point is not None:
        y = right.odd_point
        return _failure(left.lift(*y[-2:]), y, 0)
    a, b = left.normal, right.normal
    if a is None or b is None:
        raise ValueError("A side must have a certificate")
    det = _det(a, b)
    if not det:
        return Join(
            normal=_primitive(
                tuple(b[-2] * v for v in a[:-2]) + tuple(-a[-2] * v for v in b[:-2])
            )
        )
    depth = _order(det)
    if all(p.height is None or p.height >= depth for p in (left, right)):
        marker = (-a[-1], a[-2])
        return _failure(
            left.divisible_lift(*marker, depth),
            right.divisible_lift(*marker, depth),
            depth,
        )

    # Vary the less constrained normal by twice an integral equation.
    swap = left.height is None or (
        right.height is not None and right.height < left.height
    )
    source = right if swap else left
    if swap:
        a, b = b, a
    e = source.direction
    if e is None or source.height is None:
        raise ArithmeticError("No direction at finite height")
    m = 1 << source.height
    adjusted = _combine(_det(b, e) // m, a, _det(a, b) // m, e)
    fixed = tuple((_det(a, e) // m) * x for x in b)
    if swap:
        adjusted, fixed = fixed, adjusted
    if adjusted[-2:] != fixed[-2:] or not all(x % 2 for x in adjusted + fixed):
        raise ArithmeticError("Mismatched normals")
    return Join(normal=_primitive(adjusted[:-2] + tuple(-x for x in fixed[:-2])))
