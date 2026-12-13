"""Replay a finite cover of all spanning sets of nonzero five-bit columns.

Start with a basis. Every next distinct column extends a covered set by
one label. A supplied linear change of coordinates takes the extension
to another covered set. This induction requires no canonical labelling
algorithm or claim that representatives are inequivalent.

Every listed parity check depends on the five units and earlier pivots
plus one new pivot, and each label occurs at most three times. Thus the
checks form a triangular basis for all dependencies among the columns.
"""

import json
import sys
from collections import Counter
from functools import reduce
from operator import xor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from rank_five_closure import (
    LABELS,
    START,
    images,
    members,
    read_certificate,
    reduce_columns,
)


def check_basis(mask, rows):
    pivots = START
    counts = Counter()
    for row in rows:
        assert type(row) is int and row > 0 and row & mask == row
        assert (row & ~pivots).bit_count() == 1
        labels = members(row)
        assert 3 <= len(labels) <= 6 and reduce(xor, labels) == 0
        counts.update(labels)
        pivots |= row
    assert pivots == mask and len(rows) == mask.bit_count() - 5
    load = max(counts.values(), default=0)
    assert load <= 3
    return load


def check_reduction(mask, cert):
    # Rotate the input bits and reorder labels to exercise changes of basis.
    columns = [(v >> 1) | ((v & 1) << 4) for v in reversed(members(mask))]
    rows = reduce_columns(columns, cert)
    reduced = {}
    counts = Counter()
    for row in rows:
        assert 0 < row < 1 << len(columns)
        js = [j for j in range(len(columns)) if row >> j & 1]
        counts.update(js)
        assert reduce(xor, (columns[j] for j in js)) == 0
        while row:
            p = row.bit_length() - 1
            if p not in reduced:
                reduced[p] = row
                break
            row ^= reduced[p]
    assert len(reduced) == len(columns) - 5 and max(counts.values(), default=0) <= 3


def verify():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    cert = read_certificate()
    loads = Counter()
    sizes = Counter()
    weights = Counter()
    reached = {START}
    extensions = 0
    for mask in sorted(cert, key=int.bit_count):
        assert mask in reached and mask & START == START
        assert 0 < mask < 1 << 32 and not mask & 1
        changes, rows = cert[mask]
        loads[check_basis(mask, rows)] += 1
        sizes[mask.bit_count()] += 1
        weights.update(row.bit_count() for row in rows)
        missing = [v for v in LABELS if not (mask >> v & 1)]
        for x, basis in zip(missing, changes, strict=True):
            assert len(basis) == 5 and all(
                type(v) is int and v in LABELS for v in basis
            )
            new_to_old = images(basis)
            assert len(set(new_to_old)) == 32
            extended = mask | (1 << x)
            target = sum(1 << i for i in LABELS if extended >> new_to_old[i] & 1)
            assert target in cert
            reached.add(target)
            extensions += 1
        check_reduction(mask, cert)
    assert reached == cert.keys()
    return {
        "sets": len(cert),
        "extensions": extensions,
        "sizes": dict(sorted(sizes.items())),
        "max_column_load": dict(sorted(loads.items())),
        "row_weights": dict(sorted(weights.items())),
    }


if __name__ == "__main__":
    print(json.dumps(verify()))
