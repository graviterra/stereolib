"""Measure the full index on raw half-differences, without local equation tests."""

import json
import sys
from math import gcd
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_join_depth import depth_system


def require(test):
    if not test:
        raise AssertionError("Unexpected integral sign lattice")


def table(path):
    # Include both orientations, then propagate the actual two signed
    # coordinates from the left. The middle uses its first pair to enter.
    data = [(0, None)]
    shift = 0
    visible = 0
    for a in path:
        width = a.width - 2 * a.degree
        options = []
        for r in a.representatives():
            for s in (r, r ^ ((1 << a.width) - 1)):
                options.append((s % (1 << width), s >> width & 3, s >> (a.width - 2)))
        data = [
            (old | (x << shift), end)
            for old, prev in data
            for x, start, end in options
            if prev is None or start == prev
        ]
        visible |= ((1 << (2 * a.visible)) - 1) << shift
        shift += width
    rows = {r for r, _ in data}
    require(len(rows) == len(data) == 1 << (visible.bit_count() // 2))
    return rows, shift, visible


def smith_tail(signs, n, visible):
    # Column switches by a reference signing turn the generators into
    # binary indicators. Use only integer operations. After each unit
    # row pivot the other generators have zero there. Clearing the
    # selected row by column operations therefore leaves them unchanged.
    ref = min(signs)
    require(
        all(
            (r ^ ref).bit_count() % 2 == ((r ^ ref) & visible).bit_count() % 2 == 0
            for r in signs
        )
    )
    rows = {tuple(((r ^ ref) >> i) & 1 for i in range(n)) for r in signs if r != ref}
    units = 0
    while rows:
        candidates = [r for r in rows if 1 in r or -1 in r]
        if not candidates:
            break
        x = min(candidates, key=lambda r: (sum(abs(i) for i in r), r))
        j = next(j for j, t in enumerate(x) if abs(t) == 1)
        reduced = set()
        for r in rows:
            if not r[j]:
                reduced.add(r)
                continue
            factor = r[j] * x[j]
            y = tuple(a - factor * b for a, b in zip(r, x, strict=True))
            if any(y):
                reduced.add(y)
        rows = reduced
        units += 1
    require(rows)
    x = min(rows)
    primitive = tuple(z // gcd(*x) for z in x)
    j = next(i for i, t in enumerate(primitive) if t)
    index = 0
    for r in rows:
        m = r[j] // primitive[j]
        require(all(v == m * t for v, t in zip(r, primitive, strict=True)))
        index = gcd(index, m)
    total = sum(primitive) % 2
    observed = sum(t for j, t in enumerate(primitive) if visible >> j & 1) % 2
    require(observed == total)
    return units, index, total


def run(depth, length):
    path = [
        depth_system(depth, 0, 1 if j in (0, length - 1) else 2) for j in range(length)
    ]
    expected = sum(len(x.charges) for x in path) - 2 * (length - 1)
    for twist in (0, 1):
        path[0] = depth_system(depth, twist)
        rows, width, visible = table(path)
        units, index, total = smith_tail(rows, width, visible)
        require((units, index, total) == (expected - 1, 1 << depth, twist))
    return {
        "nodes": length,
        "height": depth,
        "signs_per_table": len(rows),
        "real_rank": expected,
        "binary_rank": units,
        "cyclic_order": index,
        "parity_on_generator": [0, 1],
    }


if __name__ == "__main__":
    print(
        json.dumps(
            [run(h, n) for h, n in ((1, 2), (2, 2), (3, 2), (4, 2), (2, 3))], indent=2
        )
    )
