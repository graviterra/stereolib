"""Classify five-site signed closures missing ZZZZZ but containing weights 1-3.

Write x_i,y_i for signed Z,E values.  Each single E word has a signing,
so y=Mx for some matrix with diagonal zero and all other entries +/-1.
Every matrix gives those five words.  Row and column sign changes simply
reorient y and x, preserving every word.  Simultaneously permuting rows
and columns permutes sites.  These symmetries reduce the matrices to 36.

For every representative require the ten weight-two and ten weight-three
words, branching over their possible signing equations.  The ten signed
values start as linear forms in five independent real variables.  As in
check_metric_supports, restrict parametrizes the exact kernel of one
nonzero equation.  No column signs can be fixed independently now, so
equations receives the set of *all* indices as previously used.  Prune
as soon as an all-Z signing vanishes identically.  On a line test any
nonzero generator, since its support is constant off the origin.

In this computation no feasible terminal space has dimension above one.
Therefore the sorted primitive absolute pairs classify all solutions up
to site permutation, common positive scaling and signs of the ten values.
No bound on the initial reals is imposed.  Recheck each ray directly with
all sign vectors and report every missing word using site 0 as low bit.
"""

import argparse
import json
from collections import Counter
from itertools import permutations, product
from math import gcd
from pathlib import Path

from check_metric_supports import equations, restrict

SITES = range(5)
ALL = range(10)
INDICES = [tuple(2 * i + ((w >> i) & 1) for i in SITES) for w in range(32)]
REQUIRED = sorted((w for w in range(32) if w.bit_count() in (2, 3)), key=int.bit_count)


def normalize(m):
    """Set off-diagonal row/column 0 and entry (1,2) to +1.

    Fix the first row sign at +1 since reversing all ten signs does
    nothing. The nine specified entries then determine all other signs.
    """
    e = (m[1][0] * m[1][2] * m[0][2], *m[0][1:])
    d = (1, *(m[i][0] * e[0] for i in range(1, 5)))
    return tuple(tuple(m[i][j] * d[i] * e[j] for j in SITES) for i in SITES)


def matrix_from_bits(bits):
    signs = iter(bits)

    def entry(i, j):
        if i == j:
            return 0
        if i == 0 or j == 0 or (i, j) == (1, 2):
            return 1
        return next(signs)

    return tuple(tuple(entry(i, j) for j in SITES) for i in SITES)


def matrices():
    seen = set()
    for bits in product((1, -1), repeat=11):
        a = matrix_from_bits(bits)
        if a in seen:
            continue
        for p in permutations(SITES):
            b = tuple(tuple(a[i][j] for j in p) for i in p)
            seen.add(normalize(b))
        yield a
    assert len(seen) == 2048


def closes(a, b, c, d, e):
    """The absolute signed sums of two and of three terms must intersect."""
    left = {a + b, abs(a - b)}
    return (
        abs(c + d + e) in left
        or abs(c + d - e) in left
        or abs(c - d + e) in left
        or abs(c - d - e) in left
    )


def rays_for_matrix(matrix, stats):
    columns = tuple(
        row for i in SITES for row in (tuple(int(i == j) for j in SITES), matrix[i])
    )

    def visit(forms, depth):
        dimension = len(forms[0])
        stats[dimension] += 1
        if dimension == 1:
            values = [abs(z[0]) for z in forms]
            if closes(*values[::2]):
                return
            for w in REQUIRED[depth:]:
                if not closes(*(values[j] for j in INDICES[w])):
                    return
            divisor = gcd(*values)
            pairs = [
                (values[i] // divisor, values[i + 1] // divisor)
                for i in range(0, 10, 2)
            ]
            yield tuple(sorted(pairs))
            return

        if equations(forms, INDICES[0], ALL) == [None]:
            return
        while depth < len(REQUIRED):
            rows = equations(forms, INDICES[REQUIRED[depth]], ALL)
            depth += 1
            if rows == [None]:
                continue
            for h in rows:
                yield from visit(restrict(forms, h), depth)
            return
        raise RuntimeError("A higher-dimensional terminal space needs analysis")

    yield from visit(columns, 0)


def missing(pairs):
    """Independent exhaustive check of each of the 32 words."""
    return [
        w
        for w, values in enumerate(product(*reversed(pairs)))
        if not any(
            sum(x * s for x, s in zip(values, signs)) == 0
            for signs in product((-1, 1), repeat=5)
        )
    ]


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="DIRECTORY")
    args = parser.parse_args()
    representatives = list(matrices())
    stats = Counter()
    rays = sorted({r for m in representatives for r in rays_for_matrix(m, stats)})
    records = [{"pairs": r, "missing": missing(r)} for r in rays]
    for row in records:
        z = [p[0] for p in row["pairs"]]
        assert z[-2] < z[-1] == 7
        assert 0 in row["missing"] and 15 in row["missing"]
        assert all(w == 0 or w.bit_count() >= 4 for w in row["missing"])

    # Supply the shorter distances too. Two holes at distance 5 would
    # meet the radius-three hypothesis and contradict the forced hole 15.
    examples = [
        ((0, 2), (0, 2), (0, 2), (1, 1), (3, 1)),
        ((0, 2), (3, 1), (1, 3), (4, 2), (4, 2)),
        ((3, 1), (3, 1), (5, 1), (5, 1), (2, 4)),
    ]
    examples.extend(row["pairs"] for row in records if len(row["missing"]) == 2)
    distances = set()
    for pairs in examples:
        a, b = missing(pairs)
        distances.add((a ^ b).bit_count())

    report = {
        "normalized_matrices": 2048,
        "matrix_orbits": len(representatives),
        "nodes_by_dimension": dict(stats),
        "primitive_rays": len(records),
        "rays_by_missing_count": dict(Counter(len(row["missing"]) for row in records)),
        "single_missing_word_possible": any(
            len(row["missing"]) == 1 for row in records
        ),
        "two_missing_word_distances": sorted(distances),
    }
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        output = args.export / "five.json"
        data = {"radius_three": records, "two_missing_examples": examples}
        output.write_text(json.dumps(data, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
