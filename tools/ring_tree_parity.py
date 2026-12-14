"""Simultaneous parity test on a tree of sign tables."""

from collections import defaultdict
from dataclasses import dataclass
from fractions import Fraction
from math import lcm

if __package__:
    from .ring_join_parity import Vector, _equations, _order, side
else:
    from ring_join_parity import Vector, _equations, _order, side


@dataclass(frozen=True)
class Piece:
    """Each incident edge uses a marker pair, in order, after the exterior."""

    width: int
    edges: tuple[int, ...]
    rows: tuple[int, ...]


@dataclass(frozen=True)
class TreeResult:
    """Either compatible integral equations or one obstruction modulo 2**depth.

    Numerators are residues in increasing edge order modulo 2**depth.
    The scaled_lifts give exact marker values before division. The odd
    point concatenates their divided exteriors in vertex order.
    """

    equations: tuple[Vector, ...] | None = None
    depth: int | None = None
    numerators: Vector | None = None
    scaled_lifts: tuple[Vector, ...] | None = None
    odd_point: Vector | None = None


def _validate(pieces):
    indices = defaultdict(set)
    for i, p in enumerate(pieces):
        if (
            not p.edges
            or len(set(p.edges)) != len(p.edges)
            or p.width < 2 * len(p.edges)
        ):
            raise ValueError(
                "Each node needs distinct incident edges and space for its markers"
            )
        for j, edge in enumerate(p.edges):
            if type(edge) is not int:
                raise ValueError("Edge labels must be integers")
            indices[edge].add(i)
            at = p.width - 2 * len(p.edges) + 2 * j
            if len({(r >> at ^ r >> (at + 1)) & 1 for r in p.rows}) != 2:
                raise ValueError("Both readings must occur at each marker")
    if (
        len(pieces) < 2
        or set(indices) != set(range(len(pieces) - 1))
        or any(len(ends) != 2 for ends in indices.values())
    ):
        raise ValueError("Number the edges of the tree consecutively from zero")
    seen = set()
    stack = [0]
    while stack:
        i = stack.pop()
        if i in seen:
            continue
        seen.add(i)
        for edge in pieces[i].edges:
            stack.extend(indices[edge] - seen)
    if len(seen) != len(pieces):
        raise ValueError("Disconnected pieces")
    return indices


def _eliminate(rows, target):
    """Diagonalize the row module over rationals with odd denominator.

    Every column includes its own transformation, its target entry and
    the values on the original generators. A pivot row vanishes in all
    later columns. Thus the unreduced pivot columns are triangular.
    """
    n = len(target)
    columns = [
        tuple(int(i == j) for i in range(n)) + (target[j],) + tuple(r[j] for r in rows)
        for j in range(n)
    ]
    pivots = []
    bad = []
    while columns:
        choice = min(
            (
                (_order(v), j, i)
                for j, col in enumerate(columns)
                for i, v in enumerate(col[n + 1 :])
                if v
            ),
            default=None,
        )
        if choice is None:
            bad.extend((_order(c[n]), c[:n]) for c in columns if c[n])
            break
        k, j, i = choice
        pivot = columns.pop(j)
        pivots.append((pivot, i))
        if pivot[n] and _order(pivot[n]) <= k:
            bad.append((_order(pivot[n]), pivot[:n]))
        a = pivot[n + 1 + i] >> k
        for pos, col in enumerate(columns):
            b = col[n + 1 + i] >> k
            if b:
                columns[pos] = tuple(
                    a * x - b * y for x, y in zip(col, pivot, strict=True)
                )
    if bad:
        u, z = min(bad)
        return TreeResult(depth=u, numerators=tuple(c % (1 << u) for c in z))
    # Solve target + 2*sum(c_i row_i) = 0, last pivot first.
    coefficients = [Fraction(0)] * len(rows)
    for col, i in reversed(pivots):
        rhs = -Fraction(col[n], 2) - sum(
            c * v for c, v in zip(coefficients, col[n + 1 :], strict=True)
        )
        coefficients[i] = Fraction(rhs, col[n + 1 + i])
        if coefficients[i].denominator % 2 == 0:
            raise ArithmeticError("A nonintegral coefficient survived elimination")
    return coefficients


def _edge_lift(piece, at, r, s):
    # The sum and difference of two oriented reference rows give
    # twice the two marker units. Other incident markers remain free.
    representatives = {}
    for mask in piece.rows:
        if mask >> at & 1:
            mask ^= (1 << piece.width) - 1
        representatives.setdefault(mask >> (at + 1) & 1, mask)
        if len(representatives) == 2:
            break
    a, b = representatives[0], representatives[1]
    return tuple(
        ((r + s) * (1 - 2 * (a >> j & 1)) + (r - s) * (1 - 2 * (b >> j & 1))) // 2
        for j in range(piece.width)
    )


def _witness(pieces, indices, models, root, u, residues):
    modulus = 1 << u
    lifts = []
    for p, model in zip(pieces, models, strict=True):
        row = [0] * p.width
        for pivot, v in model.pivots:
            t = pivot - p.width + 2 * len(p.edges)
            if t >= 0:
                target = residues[2 * p.edges[t // 2] + t % 2]
                k = target * pow(v[pivot], -1, modulus) % modulus
                if k:
                    row = [a + k * b for a, b in zip(row, v, strict=True)]
        lifts.append(tuple(row))
    if u == 0:
        lifts[root] = models[root].odd_point

    stack = [(root, None)]
    while stack:
        parent, entered = stack.pop()
        p = pieces[parent]
        for j, edge in enumerate(p.edges):
            if edge == entered:
                continue
            (child,) = indices[edge] - {parent}
            q = pieces[child]
            src = p.width - 2 * (len(p.edges) - j)
            dst = q.width - 2 * (len(q.edges) - q.edges.index(edge))
            delta = tuple(
                lifts[parent][src + k] - lifts[child][dst + k] for k in (0, 1)
            )
            if any(t % modulus for t in delta):
                raise ArithmeticError("Inconsistent marker residues")
            correction = _edge_lift(q, dst, *delta)
            lifts[child] = tuple(
                x + y for x, y in zip(lifts[child], correction, strict=True)
            )
            stack.append((child, edge))
    exterior = tuple(
        x
        for p, row in zip(pieces, lifts, strict=True)
        for x in row[: -2 * len(p.edges)]
    )
    if any(x % modulus for x in exterior) or sum(exterior) % (2 * modulus) != modulus:
        raise ArithmeticError("Expected an odd integral exterior")
    return TreeResult(
        depth=u,
        numerators=residues,
        scaled_lifts=tuple(lifts),
        odd_point=tuple(x // modulus for x in exterior),
    )


def tree_test(pieces: tuple[Piece, ...]) -> TreeResult:
    """Match every edge. Width is even, at least four per piece."""
    indices = _validate(pieces)
    models = [side(p.width, p.rows) for p in pieces]
    target = [0] * (2 * len(pieces) - 2)
    rows = []
    generators = []
    normals = []
    for i, (p, local) in enumerate(zip(pieces, models, strict=True)):
        if local.normal is None:
            return _witness(pieces, indices, models, i, 0, (0,) * len(target))
        normals.append(local.normal)
        slots = [2 * e + j for e in p.edges for j in (0, 1)]
        for j, t in zip(slots, local.normal[-len(slots) :], strict=True):
            target[j] += t
        for eq in _equations(dict(local.pivots), p.width):
            if any(eq[-len(slots) :]):
                row = [0] * len(target)
                for j, t in zip(slots, eq[-len(slots) :], strict=True):
                    row[j] = t
                rows.append(row)
                generators.append((i, eq))
    result = _eliminate(rows, target)
    if isinstance(result, TreeResult):
        return _witness(pieces, indices, models, 0, result.depth, result.numerators)
    scale = lcm(*(c.denominator for c in result))
    output = [[scale * t for t in normal] for normal in normals]
    for (i, eq), c in zip(generators, result, strict=True):
        multiplier = 2 * c.numerator * (scale // c.denominator)
        for j, t in enumerate(eq):
            output[i][j] += multiplier * t
    return TreeResult(equations=tuple(tuple(v) for v in output))
