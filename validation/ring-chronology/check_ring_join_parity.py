"""Compare local parity certificates with actual matched and projected rows."""

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random

from check_seven_sections import CYCLE, FIRST, SECOND, pack, solve

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_join_parity import join, side


def require(test):
    if not test:
        raise AssertionError("Invalid join certificate")


def vector(width, row):
    return tuple(1 - 2 * (row >> i & 1) for i in range(width))


def span(rows):
    """Ordinary rational row reduction, independent of the odd-pivot code."""
    basis = {}

    def reduce_row(row):
        for i, old in basis.items():
            if row[i]:
                row = tuple(v - row[i] * a for v, a in zip(row, old, strict=True))
        return row

    for row in rows:
        v = reduce_row(row)
        if any(v):
            p = next(i for i, a in enumerate(v) if a)
            basis[p] = tuple(Fraction(a, v[p]) for a in v)
    return basis, reduce_row


def certify(result, width, rows):
    values = tuple(vector(width, r) for r in rows)
    if result.normal is not None:
        normal = result.normal
        require(
            result.odd_point is None
            and len(normal) == width
            and all(i % 2 for i in normal)
        )
        require(
            all(
                sum(x * y for x, y in zip(normal, row, strict=True)) == 0
                for row in values
            )
        )
    else:
        point = result.odd_point
        require(point is not None and len(point) == width and sum(point) % 2)
        require(not any(span(values)[1](point)))


def check_inputs():
    for n, rows in (
        (2, [0, 1]),
        (5, [0]),
        (4, []),
        (4, [0, 15]),
        (4, [0, 4]),
        (4, [0, -1]),
        (4, [0, 16]),
        (4, [0, True]),
    ):
        try:
            side(n, rows)
        except ValueError:
            continue
        raise AssertionError("Bad input accepted")


def random_tests():
    rng = Random(0x71CA)
    counts = Counter()

    def sample():
        width = rng.choice((4, 6, 8, 10))
        parity = rng.randrange(2)
        choices = [r for r in range(1 << (width - 1)) if r.bit_count() % 2 == parity]
        for_marker = [
            rng.choice([r for r in choices if r >> (width - 2) == t]) for t in range(2)
        ]
        rows = set(
            for_marker
            + rng.sample(choices, rng.randrange(min(width + 2, len(choices))))
        )
        rows |= {r ^ ((1 << width) - 1) for r in rows}
        supplied = sorted(r for r in rows if r < (1 << (width - 1)))
        rng.shuffle(supplied)
        obj = side(width, [r ^ rng.choice((0, (1 << width) - 1)) for r in supplied])
        certify(obj, width, rows)
        return width - 2, rows, obj

    for _ in range(360):
        m, left, x = sample()
        n, right, y = sample()
        joined = {
            (u % (1 << m)) | ((v % (1 << n)) << m)
            for u in left
            for v in right
            if u >> m == v >> n
        }
        # Pin a global orientation only after the match.
        rows = sorted(r for r in joined if not r & 1)
        z = join(x, y)
        certify(z, m + n, rows)
        if z.normal is not None:
            counts["normal"] += 1
            require(x.normal is not None and y.normal is not None)
        else:
            counts["inherited" if z.depth == 0 else "new"] += 1
            require(z.scaled_lifts is not None)
            a, b = z.scaled_lifts
            require(
                a[-2:] == b[-2:]
                and tuple(i << z.depth for i in z.odd_point) == a[:-2] + b[:-2]
            )
            for w, table, lift in ((m + 2, left, a), (n + 2, right, b)):
                require(not any(span(vector(w, r) for r in table)[1](lift)))
            if z.depth:
                require(
                    all(i % 2 for i in a[-2:])
                    and x.normal is not None
                    and y.normal is not None
                )
            else:
                require(x.odd_point is not None or y.odd_point is not None)
    require(set(counts) == {"normal", "inherited", "new"})
    return dict(counts)


def seven():
    reports = {}
    for name, w in (("A", FIRST), ("B", SECOND), ("cycle", CYCLE)):
        rows = solve(w)
        profiles = []
        for j in range(0, 14, 2):
            order = tuple(i for i in range(14) if i not in (j, j + 1)) + (j, j + 1)
            table = [pack(tuple(r[i] for i in order)) for r in rows]
            model = side(14, table)
            certify(model, 14, table)
            require(model.normal is not None)
            if name == "cycle":
                require(model.height == 0 and len(model.pivots) == 7)
                profiles.append({"height": 0})
                continue
            x, y = w[j : j + 2]
            require(
                model.height is None
                and len(model.pivots) == 13
                and model.slope == Fraction(y, x)
            )
            sums = Counter(
                sum(v * s for v, s in zip(w[:j] + w[j + 2 :], signs, strict=True))
                for signs in product((-1, 1), repeat=12)
            )
            values = sorted({x * r + y * s for r, s in product((-2, 0, 2), repeat=2)})
            require(
                len(values) == 9
                and all(sums[z] and abs(z) not in (abs(x - y), x + y) for z in values)
            )
            profiles.append(
                {
                    "marker": [x, y],
                    "height": "fixed",
                    "old_sum_counts": {str(z): sums[z] for z in values},
                }
            )
        reports[name] = profiles
    return reports


def actual_join():
    # Separate visits in mixed-examples.tex. The two arms omitted on
    # the first shore of U are 9 and 13 in one-based numbering.
    source = solve(FIRST)
    ports = (8, 12)
    old = tuple(i for i in range(14) if i not in ports)
    left = {pack(tuple(r[i] for i in old + ports)) for r in source}
    right = {
        pack(s + marker + marker)
        for s in source
        for marker in product((0, 1), repeat=2)
    }
    x, y = side(14, left), side(18, right)
    require(x.height is None and y.height == 0)
    expected = {
        pack(tuple(r[i] for i in old) + s + tuple(r[i] for i in ports))
        for r, s in product(source, repeat=2)
    }
    rebuilt = {
        (u % 4096) | ((v % 65536) << 12)
        for u in left
        for v in right
        if u >> 12 == v >> 16
    }
    require(rebuilt == expected and len(rebuilt) == 16384)
    z = join(x, y)
    require(z.normal is not None)
    certify(z, 28, expected)
    return {
        "orientations": len(expected),
        "left_height": "fixed",
        "right_height": 0,
        "normal": z.normal,
    }


if __name__ == "__main__":
    check_inputs()
    print(
        json.dumps(
            {
                "randomized": random_tests(),
                "profiles": seven(),
                "separate_visits": actual_join(),
            },
            indent=2,
        )
    )
