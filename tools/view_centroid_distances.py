"""Fewest extra centroid distances across all views of one placement.

Input as in stereo_all_views. For each returned row c (sum zero), measure
the distance between the weighted centroids of its positive and negative
parts, each normalized to sum one. Keep that same reading in every view.
The default separates all pairs of lifts up to global depth sign and
translation. With --input-only, only the supplied placement must be unique.
With --positive, every distance must be nonzero at the supplied placement.

All calculations use integers. A signing valid on an open part of a
flat-bond line extends to the whole line by linearity. It can become
trivial at finitely many points.
"""

import argparse
import json
from itertools import combinations, count
from math import gcd
from pathlib import Path

from exact_cover import read_json
from stereo_all_views import Framework, canonical, cross, dot, regions


def inner(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def combine(x, y, s, t):
    return tuple(s * a + t * b for a, b in zip(x, y, strict=True))


def primitive(x):
    scale = gcd(*x) or 1
    return tuple(a // scale for a in x)


class Equations:
    """Homogeneous conditions on the coefficients of atoms 1 through N-1."""

    def __init__(self):
        self.rows = {}

    def reduce(self, row):
        for j, eq in self.rows.items():
            if row[j]:
                row = primitive(combine(row, eq, eq[j], -row[j]))
        return row

    def add(self, row):
        row = self.reduce(row)
        if any(row):
            j = next(i for i, a in enumerate(row) if a)
            self.rows[j] = primitive(row)

    def solve(self, seed):
        # Back substitution preserves the free coordinates up to scaling.
        values = list(seed)
        for j, eq in reversed(self.rows.items()):
            rhs = values[j] * eq[j] - inner(values, eq)
            scale = abs(eq[j]) // gcd(rhs, eq[j])
            if scale > 1:
                values = [s * scale for s in values]
            values[j] = rhs * scale // eq[j]
        return primitive(values)


def choose(size, equations, groups, *, increasing=False):
    """Keep at least one scalar nonzero in every finite group of forms.

    First try simple weights. On the free coordinates of the solution
    space each surviving form gives a nonzero polynomial along the moment
    curve. Thus only finitely many integer parameters can fail.
    """
    for t in count(0 if increasing else -1):
        if t == -1:
            seed = (1,) * size
        elif t == 0:
            seed = tuple(range(1, size + 1))
        else:
            seed = tuple(t**j for j in range(size))
        candidate = equations.solve(seed)
        for group in groups():
            if not any(inner(candidate, row) for row in group):
                if all(not any(equations.reduce(row)) for row in group):
                    return None
                break
        else:
            return candidate


def kernel(pair):
    """Kernel direction for a rank-one two-column matrix, else None."""
    x, y = pair
    for a, b in zip(x, y, strict=True):
        if a or b:
            return None if any(combine(x, y, b, -a)) else primitive((b, -a))
    raise ValueError("trivial sign on a whole line")


def factors(z, w):
    """Twice the two anchored potentials, omitting the zero anchor."""
    return (
        tuple(h - k for h, k in zip(z[1:], w[1:], strict=True)),
        tuple(h + k for h, k in zip(z[1:], w[1:], strict=True)),
    )


def comparisons(depths, input_only):
    if input_only:
        return ((depths[0], other) for other in depths[1:])
    return combinations(depths, 2)


def families(fw, input_only):
    lines, points = [], []
    for r in regions(fw):
        if len(r.signs) <= 2:
            continue
        # Keep one sign per global reflection class, starting with the input.
        active = 0
        for mask in r.signs:
            active |= mask
        flips = [0] + [m for m in r.signs if 0 < m < (m ^ active)]
        if r.kind == "circle":
            u = next(u for u in fw.directions if dot(u, r.axis) == 0)
            second = canonical(cross(u, r.axis))
            for a, b in comparisons(flips, input_only):
                first_pair = factors(fw.lift(r.axis, a), fw.lift(r.axis, b))
                second_pair = factors(fw.lift(second, a), fw.lift(second, b))
                lines.append(tuple(zip(first_pair, second_pair, strict=True)))
        else:
            points.append((r.axis, flips))
    return lines, points


def one_conditions(lines):
    equations = Equations()
    for p, q in lines:
        kp, kq = kernel(p), kernel(q)
        if kp is None and kq is None:
            return None
        if kp is None:
            equations.add(combine(*p, *kq))
        if kq is None:
            equations.add(combine(*q, *kp))
    return equations


def residual(lines, first):
    """All surviving nontrivial factor pairs on the lines after one test."""
    for p, q in lines:
        for x, y in (p, q):
            a, b = inner(x, first), inner(y, first)
            if not (a or b):
                raise ArithmeticError("an entire line survived")
            u, v = combine(*p, b, -a), combine(*q, b, -a)
            if any(u) and any(v):
                yield u, v


def contrasts(fw, *, input_only=False, positive=False):
    lines, points = families(fw, input_only)
    size = len(fw.xyz) - 1
    displacement = tuple(
        tuple(p[j] - fw.xyz[0][j] for p in fw.xyz[1:]) for j in range(3)
    )

    def line_groups():
        if positive:
            yield displacement
        for p, q in lines:
            yield p
            yield q

    def point_groups(skip=None):
        for axis, flips in points:
            depths = [fw.lift(axis, m) for m in flips]
            if skip is not None:
                # Only pairs tied by the first probe require another test.
                readings = [abs(inner(d[1:], skip)) for d in depths]
            for i, j in comparisons(range(len(depths)), input_only):
                if skip is None or readings[i] == readings[j]:
                    p, q = factors(depths[i], depths[j])
                    yield (p,)
                    yield (q,)

    def all_groups():
        yield from line_groups()
        yield from point_groups()

    def solve():
        if not lines and not points:
            return [], "already_unique"
        eq = one_conditions(lines)
        if eq is not None:
            single = choose(size, eq, all_groups)
            if single is not None:
                if any(residual(lines, single)):
                    raise ArithmeticError("missed axis on a line")
                return [single], "single_suffices"
        first = choose(size, Equations(), line_groups)

        def remaining():
            if positive:
                yield displacement
            for p, q in residual(lines, first):
                yield (p,)
                yield (q,)
            yield from point_groups(first)

        second = choose(size, Equations(), remaining, increasing=True)
        if second is None:
            raise ArithmeticError("nontrivial factor vanished")
        return [first, second], (
            "two_injective_factors" if eq is None else "incompatible_linear_conditions"
        )

    rows, reason = solve()
    return {
        "minimum": len(rows),
        "reason": reason,
        "scope": "input_only" if input_only else "all_pairs",
        "positive_required": positive,
        "line_pairs": len(lines),
        "point_pairs": sum(
            (len(flips) - 1 if input_only else len(flips) * (len(flips) - 1) // 2)
            for _, flips in points
        ),
        "coefficients": [[-sum(row), *row] for row in rows],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--input-only", action="store_true")
    parser.add_argument("--positive", action="store_true")
    args = parser.parse_args()
    print(
        json.dumps(
            contrasts(
                Framework(read_json(args.input)),
                input_only=args.input_only,
                positive=args.positive,
            ),
            indent=2,
        )
    )
