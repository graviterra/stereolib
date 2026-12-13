"""Sparse parity checks for binary tables of dimension at most five."""

import json
from collections import defaultdict
from functools import lru_cache
from itertools import pairwise
from pathlib import Path

from contact_codes import basis, transpose

FILE = (
    Path(__file__).resolve().parents[1]
    / "docs/papers/data/rank-five-closure/certificate.json"
)
LABELS = range(1, 32)
UNITS = (1, 2, 4, 8, 16)
START = sum(1 << x for x in UNITS)


@lru_cache(maxsize=1)
def read_certificate():
    """Bit x of a mask means the label x, not the x-th input position."""
    records = json.loads(FILE.read_text(encoding="ascii"))
    return {int(mask): entry for mask, entry in records.items()}


def members(mask):
    return [v for v in LABELS if mask >> v & 1]


def images(basis):
    """Table of all linear combinations of the ordered basis."""
    table = [0]
    for v in basis:
        table += [x ^ v for x in table]
    return table


def reduce_columns(columns, cert):
    """Return check masks indexed by input position for a simple spanning list."""
    if len(set(columns)) != len(columns) or not all(
        type(x) is int and x in LABELS for x in columns
    ):
        raise ValueError("need distinct nonzero five-bit columns")
    # First use an arbitrary basis as the unit vectors.
    table = [0]
    rest = []
    for x in columns:
        if x in table:
            rest.append(x)
        else:
            table += [y ^ x for y in table]
    if len(table) != 32:
        raise ValueError("columns must span all five dimensions")
    mask = START
    for label in rest:
        x = table.index(label)
        assert not (mask >> x & 1)
        index = x - 1 - (mask & ((1 << x) - 1)).bit_count()
        new_to_old = images(cert[mask][0][index])
        extended = mask | (1 << x)
        mask = sum(1 << i for i in LABELS if extended >> new_to_old[i] & 1)
        table = [table[v] for v in new_to_old]
    positions = {label: j for j, label in enumerate(columns)}
    return tuple(
        sum(1 << positions[table[v]] for v in members(check)) for check in cert[mask][1]
    )


def rank_five_checks(generators, width):
    """Remove duplicates, find sparse checks and link copies along paths.

    The list of unit columns appended in dimensions above the true rank
    is only used for the basis lookup. Those labels cannot occur in any
    dependence. Every returned row uses just the input coordinates.
    """
    rows = basis(generators)
    r = len(rows)
    if r > 5:
        raise ValueError("dimension exceeds five")
    groups = defaultdict(list)
    for j, v in enumerate(transpose(rows, width)):
        groups[v].append(j)
    result = [1 << i for i in groups.pop(0, [])]
    labels = list(groups)
    helper = labels + [1 << i for i in range(r, 5)]
    direct = reduce_columns(helper, read_certificate())
    for positions in groups.values():
        result.extend((1 << i) | (1 << j) for i, j in pairwise(positions))
    # A singleton can absorb all three incidences. With copies, put up
    # to two on the first and any third on the last end of the path.
    used = defaultdict(int)
    for check in direct:
        if check >> len(labels):
            raise ArithmeticError("unexpected incidence of an appended unit")
        value = 0
        for j, label in enumerate(labels):
            if check >> j & 1:
                value |= 1 << groups[label][0 if used[label] < 2 else -1]
                used[label] += 1
        result.append(value)
    if (
        len(result) != width - r
        or any((x & y).bit_count() % 2 for x in result for y in rows)
        or any(v > 3 for v in used.values())
        or len(basis(direct)) != len(direct)
    ):
        raise ArithmeticError("invalid dependence certificate")
    return tuple(result)
