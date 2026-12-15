"""Construct empty lattice simplices with prescribed finite abelian quotients.

Use products of binary intervals and configurations of 9, 20, 42 or 96 sites.
The first coordinates recover an integral projected average. Any nonconstant
one would force a tag average of 1/2, excluded by an odd diagonal factor.
See docs/papers/ring-motion-manuscript/nine-groups.tex for the proof.
"""

import argparse
import json
from itertools import combinations_with_replacement, product
from math import gcd, prod

# Zero-tag origin, unimodular common frame, one tag pivot, then the rest.
_PRISM = (
    (0, 0, 0, 0),
    (0, 1, 0, 0),
    (0, 1, 1, 0),
    (1, 1, 0, 0),
    (2, 0, 0, 1),
    (0, 2, 1, 0),
    (1, 0, 1, 1),
    (1, 0, -1, 0),
    (1, 1, 1, 0),
)


def _twenty():
    # The twenty sites of Edel et al., in the even coordinate-sum lattice.
    # Each of the three opposite pairs at either center gets different tags.
    rows = []
    for x in (1, 2):
        for i, j in product((0, 1), repeat=2):
            rows.append((x, x, 2 * i, 2 * j, i))
        rows.extend(((x - 1, x + 1, 1, 1, 0), (x + 1, x - 1, 1, 1, 1)))
    for x in (1, 2):
        for z, w in ((0, 1), (1, 0), (1, 2), (2, 1)):
            rows.append((x, 3 - x, z, w, 0))
    frame = [
        (1, 1, 0, 0),
        (1, 1, 0, 2),
        (2, 2, 0, 0),
        (0, 2, 1, 1),
        (1, 2, 0, 1),
        (1, 1, 2, 0),
    ]
    rows.sort(key=lambda v: frame.index(v[:4]) if v[:4] in frame else len(frame))
    return tuple((x, y, z, (x + y + z + w) // 2, tag) for x, y, z, w, tag in rows)


_TWENTY = _twenty()


def _edel_block(left_a, left_b, frame):
    """Edel's 42 and 96 sites, in the affine lattice of odd coordinate sum."""
    a = [(1, 1, 0), (1, 0, 1), (0, 1, 1)]
    b = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)]
    a += [tuple(-x for x in v) for v in a]
    b += [tuple(-x for x in v) for v in b]
    if left_a is None:
        left_a, left_b = a, b
    rows = {}
    for x, y in product(left_a, b):
        rows[x + y] = int(x[0] == 2 if len(x) == 2 else sum(x) > 0)
    for x, y in product(left_b, a):
        rows[x + y] = int(sum(y) > 0)
    ordered = frame + [v for v in rows if v not in frame]
    return tuple((*v[:-1], (sum(v) - 1) // 2, rows[v]) for v in ordered)


_FORTY_TWO = _edel_block(
    [(0, 0), (1, 1), (2, 0)],
    [(0, 1), (1, 2), (2, 1)],
    [
        (0, 0, 0, 0, 1),
        (0, 0, 0, 0, -1),
        (0, 0, 0, 1, 0),
        (0, 0, 1, 0, 0),
        (1, 1, 0, 0, 1),
        (0, 1, 0, -1, -1),
        (2, 0, 0, 0, 1),
    ],
)

_NINETY_SIX = _edel_block(
    None,
    None,
    [
        (0, -1, -1, 0, 0, 1),
        (0, -1, -1, 0, 0, -1),
        (0, -1, -1, 0, 1, 0),
        (0, -1, -1, 1, 0, 0),
        (-1, 0, -1, 0, 0, 1),
        (-1, -1, 0, 0, 0, 1),
        (0, 0, -1, 0, -1, -1),
        (0, 1, 1, 0, 0, 1),
    ],
)
_BLOCKS = (_PRISM, _TWENTY, _FORTY_TWO, _NINETY_SIX)


def _invariant_factors(orders):
    # Each gcd/lcm comparator sorts all prime valuations simultaneously.
    factors = []
    for order in orders:
        if type(order) is not int or order < 2:
            raise ValueError("cyclic orders must be integers at least two")
        factors.append(order)
        for i in range(len(factors) - 1, 0, -1):
            x, y = factors[i - 1 : i + 1]
            if y % x == 0:
                break
            g = gcd(x, y)
            factors[i - 1 : i + 1] = [g, x // g * y]
    return [x for x in factors if x > 1]


def _layout(d, factors):
    odd_rank = sum(x & (x - 1) != 0 for x in factors)
    even_rank = sum(x % 2 == 0 for x in factors)
    # A product minimal in the number of nonbinary blocks needs at most
    # ceil(log2(d+1)) blocks. Dropping a redundant block relaxes both ranks.
    limit = d.bit_length()
    for count in range(limit + 1):
        choices = []
        for indices in combinations_with_replacement(range(len(_BLOCKS)), count):
            capacity = prod(len(_BLOCKS[i]) for i in indices)
            b = (d // capacity).bit_length()
            r = sum(3 + i for i in indices) + b
            if r + odd_rank <= d and r + count + even_rank <= d:
                choices.append((r, capacity << b, indices, b))
        if choices:
            return min(choices)[2:]
    raise ValueError("group exceeds the capacity of these product constructions")


def _labels(indices, b, count):
    blocks = [_BLOCKS[i] for i in indices]
    sizes = [len(block) for block in blocks] + [2] * b
    origin = (0,) * len(sizes)
    frame = [origin]
    tags = []
    for i, size in enumerate(sizes):
        rank = 1 if size == 2 else 3 + indices[i]
        for h in range(1, rank + 1):
            frame.append(origin[:i] + (h,) + origin[i + 1 :])
        if size != 2:
            tags.append(origin[:i] + (rank + 1,) + origin[i + 1 :])
    selected = dict.fromkeys(frame + tags)
    for ix in product(*(range(size) for size in sizes)):
        if len(selected) == count:
            break
        selected[ix] = None
    for ix in selected:
        cells = [block[ix[i]] for i, block in enumerate(blocks)]
        common = [v for cell in cells for v in cell[:-1]]
        yield common + list(ix[len(blocks) :]) + [cell[-1] for cell in cells]


def construct(d, orders=()):
    """Return d+1 integer vertices as rows, plus a certificate of emptiness.

    The quotient is a direct sum of cyclic groups of the requested orders.
    A ValueError for insufficient capacity is not a general impossibility test.
    """
    if type(d) is not int or d < 1:
        raise ValueError("dimension must be a positive integer")
    factors = _invariant_factors(orders)
    indices, b = _layout(d, factors)
    labels = list(_labels(indices, b, d + 1))
    diagonal = [1] * (d - len(factors)) + factors
    # The first r diagonal entries are 1. Every tag scale is odd. This
    # remains true for a pure 2-group by the second layout inequality.
    vertices = []
    for i, label in enumerate(labels):
        row = [(x - y) * scale for x, y, scale in zip(label, labels[0], diagonal)]
        row.extend([0] * (d - len(label)))
        if i > len(label):
            row[i - 1] = diagonal[i - 1]
        vertices.append(row)
    return {
        "dimension": d,
        "invariant_factors": factors,
        "prisms": indices.count(0),
        "twenties": indices.count(1),
        "forty_twos": indices.count(2),
        "ninety_sixes": indices.count(3),
        "bits": b,
        "labels": labels,
        "vertices": vertices,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("dimension", type=int)
    parser.add_argument("orders", nargs="*", type=int)
    args = parser.parse_args()
    try:
        print(json.dumps(construct(args.dimension, args.orders)))
    except ValueError as exc:
        parser.error(str(exc))
