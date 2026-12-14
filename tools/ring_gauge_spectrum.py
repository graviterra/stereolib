"""Minimum fibre counts and exact sign spans from a sparse Walsh spectrum.

A set bit is a negative sign. Candidates are origin + span(directions)
over GF(2), closed under simultaneous reversal. Each observation is a
mask of even weight, read as the product of the chosen signs. Equations
are integer rows imposed on the real signs. Multiplicities count reversal
pairs, over the image of the candidate set under the observations.

With the hidden dimension and optional uniformity limit held fixed,
arithmetic cost is polynomial in the input size. The sparse products
can still be large. No list of all signings or all readings is needed.
"""

from collections.abc import Iterable
from dataclasses import dataclass
from math import gcd

if __package__:
    from .ring_join_parity import _equations, _insert
else:
    from ring_join_parity import _equations, _insert

Vector = tuple[int, ...]
Spectrum = dict[int, int]


def _parity(x: int) -> int:
    return x.bit_count() % 2


def _basis(rows: Iterable[int]) -> Vector:
    pivots = {}
    for x in rows:
        while x:
            i = (x & -x).bit_length() - 1
            if i not in pivots:
                pivots[i] = x
                break
            x ^= pivots[i]
    return tuple(pivots[i] for i in sorted(pivots))


def _kernel(size: int, rows: Iterable[int]) -> Vector:
    basis = _basis(rows)
    occupied = sum(row & -row for row in basis)
    result = []
    for j in range(size):
        if occupied >> j & 1:
            continue
        x = 1 << j
        for row in reversed(basis):
            if _parity(x & row):
                x ^= row & -row
        result.append(x)
    return tuple(result)


def _span(basis: Vector):
    # A reflected Gray walk only visits the hidden shifts.
    x = 0
    yield x
    for j in range(1, 1 << len(basis)):
        x ^= basis[(j & -j).bit_length() - 1]
        yield x


def _apply(basis: Vector, x: int) -> int:
    result = 0
    while x:
        result ^= basis[(x & -x).bit_length() - 1]
        x &= x - 1
    return result


def _add(out: Spectrum, i: int, value: int):
    total = out.get(i, 0) + value
    if total:
        out[i] = total
    else:
        out.pop(i, None)


def _accumulate(out: Spectrum, left: Spectrum, right: Spectrum):
    for i, a in left.items():
        for j, b in right.items():
            _add(out, i ^ j, a * b)


def _cost(width, rows, origin, labels):
    # E = sum of squared scores, zero precisely at simultaneous solutions.
    result = {}
    for row in rows:
        row = tuple(row)
        if len(row) != width or any(type(a) is not int for a in row):
            raise ValueError("Expected one integer coefficient per arm")
        linear = {}
        for i, a in enumerate(row):
            _add(linear, labels[i], -a if (origin >> i) & 1 else a)
        _accumulate(result, linear, linear)
    factor = gcd(*result.values())
    return {i: a // factor for i, a in result.items()}


def _minimum(cost: Spectrum, hidden: Vector):
    """Lowest nonzero coefficient of the product excluding the zero shift.

    Return the minimum and the spectrum of a nonnegative function on the
    minimizing solutions, or on all candidates in empty fibres for min 0.
    """
    count = 1 << len(hidden)
    if not cost:
        return count, {0: 1}
    limit = 0
    while True:
        # Truncate in the formal variable, never in Walsh frequency.
        coefficients = [{0: 1}] + [{} for _ in range(limit)]
        for step, shift in enumerate(_span(hidden)):
            if shift == 0:
                continue
            shifted = {v: (-a if _parity(v & shift) else a) for v, a in cost.items()}
            for j in range(min(limit, step), -1, -1):
                out = coefficients[j - 1].copy() if j else {}
                _accumulate(out, coefficients[j], shifted)
                coefficients[j] = out
        for j, coefficient in enumerate(coefficients):
            if not coefficient:
                continue
            if j == 0:
                holes = {}
                _accumulate(holes, coefficient, cost)
                if holes:
                    return 0, holes
            return j + 1, coefficient
        if limit == count - 1:
            raise ArithmeticError("Missing leading coefficient of a monic product")
        limit = min(2 * limit + 1, count - 1)


def _point(terms: Spectrum) -> int:
    """Choose the half with larger conditional mean at each binary split."""
    point = 0
    while len(terms) > 1:
        bit = next(k & -k for k in terms if k)
        negative = terms.get(bit, 0) < 0
        if negative:
            point |= bit
        reduced = {}
        for k, v in terms.items():
            _add(reduced, k & ~bit, -v if k & bit and negative else v)
        terms = reduced
    if terms.get(0, 0) <= 0:
        raise ArithmeticError("Expected a nonnegative nonzero function")
    return point


def _uniform(terms: Spectrum, hidden: Vector, rank_limit: int) -> bool | None:
    # Average over the shifts. This is positive exactly on minimum fibres.
    avg = {k: v for k, v in terms.items() if all(not _parity(k & h) for h in hidden)}
    if 2 * avg[0] > sum(abs(v) for v in avg.values()):
        return True
    basis = _basis(avg)
    if len(basis) > rank_limit:
        return None
    # Evaluate the Walsh series on its effective variables by butterflies.
    # The pivot coordinates restrict to a basis on the frequency space.
    pivots = tuple(row & -row for row in basis)
    values = [0] * (1 << len(basis))
    for k, v in avg.items():
        index = sum(1 << i for i, p in enumerate(pivots) if k & p)
        values[index] = v
    for i in range(len(basis)):
        bit = 1 << i
        for j in range(len(values)):
            if not j & bit:
                a, b = values[j], values[j | bit]
                values[j] = a + b
                values[j | bit] = a - b
    return all(values)


def _parity_result(terms: Spectrum, labels: Vector, origin: int):
    # Weighted Gram matrix, with an exact positive weight on each row
    # in the desired set. Only the zero, one- and two-arm moments enter.
    basis = {}
    for i, u in enumerate(labels):
        row = tuple(
            (-1 if ((origin >> j) ^ (origin >> i)) & 1 else 1) * terms.get(u ^ v, 0)
            for j, v in enumerate(labels)
        )
        _insert(basis, row)
    for row in basis.values():
        if sum(row) % 2:
            return tuple(basis.values()), row, None
    equations = tuple(_equations(basis, len(labels)))
    normal = tuple(map(sum, zip(*equations, strict=True)))
    if len(normal) != len(labels) or not all(v % 2 for v in normal):
        raise ArithmeticError("Invalid all-odd certificate")
    return tuple(basis.values()), None, normal


@dataclass(frozen=True)
class Minimum:
    """Scope is exactly the requested affine candidates and observations.

    If minimum is zero, witness is an unsatisfied candidate in an empty
    fibre. The minimizing sign set is then empty and both spans have rank
    zero. Otherwise witness is a solution. uniform=None leaves equality of
    counts on the other fibres undecided, without affecting the minimum.
    """

    words: int
    choices: int
    minimum: int
    uniform: bool | None
    witness: int
    spectrum_size: int
    directions: Vector
    rows: tuple[Vector, ...]
    odd_point: Vector | None
    normal: Vector | None


def analyze(
    width: int,
    directions: Iterable[int],
    observations: Iterable[int],
    equations: Iterable[Iterable[int]],
    *,
    origin: int = 0,
    uniform_rank_limit: int = 12,
) -> Minimum:
    """Analyze the least populated fibres, without assuming sign uniqueness.

    The optional uniformity check uses at most 2**uniform_rank_limit dense
    entries. It is separate from all the other results.
    """
    if type(width) is not int or width < 1:
        raise ValueError("Expected a positive arm count")
    if type(uniform_rank_limit) is not int or uniform_rank_limit < 0:
        raise ValueError("Expected a nonnegative uniformity rank limit")
    dirs = tuple(directions)
    obs = tuple(observations)
    full = (1 << width) - 1
    if any(type(v) is not int or v < 0 or v > full for v in (origin, *dirs, *obs)):
        raise ValueError("A mask is outside the declared arms")
    if any(_parity(v) for v in obs):
        raise ValueError("An observation must be unchanged by reversal")
    # Pick the unique representative whose first arm is positive.
    pinned = _basis(v ^ (full if v & 1 else 0) for v in dirs)
    if len(pinned) + 1 != len(_basis(dirs)):
        raise ValueError("Directions must contain simultaneous reversal in their span")
    origin ^= full if origin & 1 else 0
    labels = tuple(
        sum(1 << i for i, row in enumerate(pinned) if row >> j & 1)
        for j in range(width)
    )
    tests = tuple(
        sum(_parity(row & v) << i for i, row in enumerate(pinned)) for v in obs
    )
    hidden = _kernel(len(pinned), tests)
    minimum, terms = _minimum(_cost(width, equations, origin, labels), hidden)
    witness = origin ^ _apply(pinned, _point(terms))
    uniform = _uniform(terms, hidden, uniform_rank_limit)
    choices = 1 << len(hidden)
    words = (1 << len(pinned)) // choices
    if not minimum:
        return Minimum(
            words, choices, 0, uniform, witness, len(terms), (), (), None, (1,) * width
        )

    # Equality in the triangle inequality detects all characters that
    # are constant on the support, including those constantly negative.
    checks = [v for v, a in terms.items() if abs(a) == terms[0]]
    span = (full, *(_apply(pinned, x) for x in _kernel(len(pinned), checks)))
    rows, odd, normal = _parity_result(terms, labels, origin)
    return Minimum(
        words, choices, minimum, uniform, witness, len(terms), span, rows, odd, normal
    )
