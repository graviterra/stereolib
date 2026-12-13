"""Parity check bases of column weight at most four in dimension six.

Project along a generator column to get a five-dimensional configuration.
Use the rank-five transition maps with a different list of check bases.
In these lists the first four rows (or all rows if fewer) are sinks.
For each label of load three its nonsink occurrences form an interval,
and no consecutive pair is shared by two such intervals.
"""

import json
from collections import defaultdict
from functools import lru_cache, reduce
from itertools import pairwise
from operator import xor
from pathlib import Path

from contact_codes import basis, transpose
from rank_five_closure import rank_five_checks, read_certificate, reduce_columns

FILE = (
    Path(__file__).resolve().parents[1]
    / "docs/papers/data/rank-six-closure/certificate.json"
)
ODD = sum(1 << v for v in range(1, 32) if v.bit_count() % 2)


@lru_cache(maxsize=1)
def ordered_certificate():
    """Retain all extension maps, even at the skipped intermediate set."""
    data = json.loads(FILE.read_text(encoding="ascii"))
    return {
        m: (changes, () if m == ODD else data[str(m)])
        for m, (changes, _) in read_certificate().items()
    }


def project(x, pivot):
    """Clear the top bit of the pivot, then remove this bit position."""
    bit = 1 << (pivot.bit_length() - 1)
    if x & bit:
        x ^= pivot
    return (x & (bit - 1)) | ((x >> 1) & ~(bit - 1))


def contraction(labels):
    """Choose a pivot avoiding the omitted affine hyperplane.

    A bad pivot e gives a linear functional with value zero on e and
    one on every other column. If all pivots were bad, differences give
    all pair indicators, of rank len(labels)-1. This exceeds six because
    a bad projection has sixteen distinct labels besides the pivot.
    """
    for p, pivot in enumerate(labels):
        groups = defaultdict(list)
        for i, v in enumerate(labels):
            if i != p:
                groups[project(v, pivot)].append(i)
        if len(groups) == 16 and any(
            all((a & v).bit_count() % 2 for v in groups) for a in range(1, 32)
        ):
            continue
        checks = reduce_columns(list(groups), ordered_certificate())
        if len(checks) != len(groups) - 5:
            raise ArithmeticError("missing ordered basis")
        return p, checks, list(groups.values())
    raise ArithmeticError("no admissible projection")


def split_pairs(checks, groups):
    """Insert the equality check for each double label before lifting."""
    k = min(4, len(checks))
    rows = [0] * len(checks)
    after = {}
    tail = []
    for j, copies in enumerate(groups):
        used = [i for i, row in enumerate(checks) if row >> j & 1]
        if len(copies) == 1:
            for i in used:
                rows[i] |= 1 << copies[0]
            continue
        a, b = copies
        pair = (1 << a) | (1 << b)
        # Sinks come first. At load three the first copy receives two
        # incidences, preferring sinks, and the second takes the third.
        first_count = 2 if len(used) == 3 else 1
        for pos, i in enumerate(used):
            rows[i] |= 1 << (a if pos < first_count else b)
        if len(used) == 3 and used[1] >= k:
            # Insert between the first two nonsink occurrences. The
            # interval condition protects every other load-three label.
            link = used[0] if used[0] >= k else used[1]
            if link in after:
                raise ArithmeticError("shared insertion point")
            after[link] = pair
        else:
            tail.append(pair)
    ordered = []
    for i, row in enumerate(rows):
        ordered.append(row)
        if i in after:
            ordered.append(after[i])
    return k, ordered + tail


def simple_checks(labels):
    """Distinct nonzero columns spanning six dimensions, indexed in order."""
    p, checks, groups = contraction(labels)
    k, rows = split_pairs(checks, groups)
    for i, row in enumerate(rows):
        total = reduce(xor, (v for j, v in enumerate(labels) if row >> j & 1), 0)
        if total == labels[p]:
            rows[i] |= 1 << p
        elif total:
            raise ArithmeticError("invalid quotient check")

    # Take the active nonsinks in order and end at one active sink if
    # available. Descending updates use the original predecessor each time.
    active = [i for i, row in enumerate(rows) if row >> p & 1]
    chain = [i for i in active if i >= k] + [i for i in active if i < k][:1]
    for j, i in pairwise(reversed(chain)):
        rows[j] ^= rows[i]
    if len(basis(rows)) != len(labels) - 6 or any(
        sum(row >> j & 1 for row in rows) > 4 for j in range(len(labels))
    ):
        raise ArithmeticError("invalid contracted basis")
    return rows


def rank_six_checks(generators, width):
    """Return independent parity masks on the original coordinates."""
    rows = basis(generators)
    if len(rows) < 6:
        return rank_five_checks(rows, width)
    if len(rows) > 6:
        raise ValueError("dimension exceeds six")
    positions = defaultdict(list)
    for j, label in enumerate(transpose(rows, width)):
        positions[label].append(j)
    result = [1 << j for j in positions.pop(0, [])]
    for copies in positions.values():
        result.extend((1 << i) | (1 << j) for i, j in pairwise(copies))
    # Each end of a nontrivial equality path takes at most two checks.
    used = [0] * len(positions)
    for row in simple_checks(list(positions)):
        lifted = 0
        for j, copies in enumerate(positions.values()):
            if row >> j & 1:
                lifted |= 1 << copies[0 if used[j] < 2 else -1]
                used[j] += 1
        result.append(lifted)
    return tuple(result)
