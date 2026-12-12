#!/usr/bin/env python3
"""Construct exact heights for a cyclic sign word over a simple rational polygon.

Position i reads det(P[i+1]-P[i], P[i+2]-P[i], P[i+3]-P[i]) with cyclic
indices. Use '+' or '-' for strict signs and '0' for exact coplanarity.
Every consecutive projected triple must be noncollinear. The lift fixes the
projection and induces spatial edge lengths. Local prescribed-length existence
requires a separate regularity argument for singular edge-line arrangements.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path


def rational_polygon(n):
    """Sample a rational circle around all four quadrants in cyclic order."""
    if n < 3:
        raise ValueError("a ring needs at least three vertices")
    result = []
    for i in range(n):
        quadrant, numerator = divmod(4 * i, n)
        t = Fraction(numerator, n)
        x, y = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        result.append(((x, y), (-y, x), (-x, -y), (y, -x))[quadrant])
    return result


def _cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _homogeneous(point):
    x, y = map(Fraction, point)
    w = lcm(x.denominator, y.denominator)
    return (int(x * w), int(y * w), w)


def read_polygon(path):
    """Read JSON coordinate pairs without coercing containers or booleans to coordinates."""
    points = json.loads(path.read_text(), parse_float=Fraction)
    if not isinstance(points, list) or not all(
        isinstance(point, list) and len(point) == 2
        and all(isinstance(value, (int, str, Fraction)) and not isinstance(value, bool)
                for value in point)
        for point in points
    ):
        raise ValueError("expected a JSON array of [x,y] pairs with finite rational coordinates")
    return points


def _runs(word):
    """Return cyclic runs of occupied positions after deleting zeroes."""
    if set(word) - set("+-0"):
        raise ValueError("use only '+', '-' and '0' in a sign word")
    runs = []
    for i, sign in enumerate(word):
        if sign == "0":
            continue
        if not runs or word[runs[-1][0]] != sign:
            runs.append([])
        runs[-1].append(i)
    if len(runs) > 1 and word[runs[0][0]] == word[runs[-1][0]]:
        runs[0] = runs.pop() + runs[0]
    return runs


def _det(a, b, c):
    return _dot(a, _cross(b, c))


def _sign(value):
    return (value > 0) - (value < 0)


class Ring:
    """Simple cyclic rational polygon with a nonzero turn at every vertex."""

    def __init__(self, polygon):
        self.points = tuple(_homogeneous(p) for p in polygon)
        n = len(self.points)
        if n < 3:
            raise ValueError("a ring needs at least three vertices")
        self.lines = []
        for i in range(n):
            # Consecutive triples i and i+1 meet along edge (i+1,i+2).
            line = _cross(self.points[(i + 1) % n], self.points[(i + 2) % n])
            divisor = gcd(*line)
            if divisor == 0:
                raise ValueError("consecutive vertices must be distinct")
            self.lines.append(tuple(a // divisor for a in line))
        sides = [[_sign(_dot(line, point)) for point in self.points] for line in self.lines]
        orientation = sides[0][0]
        self.convex = orientation != 0 and all(
            side == orientation for i, row in enumerate(sides) for j, side in enumerate(row)
            if j not in ((i + 1) % n, (i + 2) % n))
        if not self.convex:
            if any(row[i] == 0 for i, row in enumerate(sides)):
                raise ValueError("every consecutive projected triple must be noncollinear")
            xy = [(Fraction(x, w), Fraction(y, w)) for x, y, w in self.points]
            for i, j in combinations(range(n), 2):
                if j - i in (1, n - 1):
                    continue
                a, b = (i + 1) % n, (i + 2) % n
                c, d = (j + 1) % n, (j + 2) % n
                if sides[i][c] * sides[i][d] > 0 or sides[j][a] * sides[j][b] > 0:
                    continue
                # Includes endpoint contacts and collinear overlaps.
                if all(max(min(xy[a][k], xy[b][k]), min(xy[c][k], xy[d][k])) <=
                       min(max(xy[a][k], xy[b][k]), max(xy[c][k], xy[d][k])) for k in (0, 1)):
                    raise ValueError("nonadjacent edges meet")
        self.uniform = self.convex or all(_det(*triple) != 0 for triple in combinations(self.lines, 3))
        self.turn_products = [row[i] * row[(i + 3) % n] for i, row in enumerate(sides)]

    def _relation(self, indices):
        """Cofactor dependence of four columns, in the order supplied."""
        lines = [self.lines[i] for i in indices]
        return [(-1)**j * _det(*(lines[:j] + lines[j + 1:])) for j in range(4)]

    def _minimal_relation(self, indices):
        """Return a full-support dependence only for a minimal dependent subset."""
        if len(indices) == 4:
            relation = self._relation(indices)
        elif len(indices) == 3:
            a, b, c = (self.lines[i] for i in indices)
            ab = _cross(a, b)
            if not any(ab) or _dot(ab, c) != 0:
                return None
            k = next(k for k, v in enumerate(ab) if v)
            relation = [_cross(b, c)[k], _cross(c, a)[k], ab[k]]
        else:
            a, b = (self.lines[i] for i in indices)
            if any(_cross(a, b)):
                return None
            k = next(k for k, v in enumerate(a) if v)
            relation = [b[k], -a[k]]
        return relation if all(relation) else None

    def _covered_jumps(self, target, occupied):
        # The extreme rays of the sign-compatible dependence cone are the
        # conformal minimal dependences. Their sum must cover the whole support.
        jumps = [0] * len(target)
        missing = set(occupied)
        for size in (2, 3, 4):
            for indices in combinations(occupied, size):
                if missing.isdisjoint(indices):
                    continue
                relation = self._minimal_relation(indices)
                if relation is None:
                    continue
                direction = _sign(relation[0]) * target[indices[0]]
                if all(direction * _sign(v) == target[i] for i, v in zip(indices, relation)):
                    for i, v in zip(indices, relation):
                        jumps[i] += direction * v
                    missing.difference_update(indices)
                    if not missing:
                        return jumps
        return None

    def _uniform_jumps(self, target, occupied, runs):
        if self.convex:
            if len(runs) < 4:
                return None
            candidates = [tuple(run[0] for run in runs[:4])]
        else:
            candidates = combinations(occupied, 4)
        for seed in candidates:
            relation = self._relation(seed)
            direction = _sign(relation[0]) * target[seed[0]]
            if all(direction * _sign(v) == target[i] for i, v in zip(seed, relation)):
                break
        else:
            return None

        # Give every other occupied column its sign. Three seed columns cancel
        # the resulting residual by Cramer's rule with a positive common scale.
        extra = [i for i in occupied if i not in seed]
        residual = tuple(-sum(target[i] * self.lines[i][k] for i in extra) for k in range(3))
        a, b, c = (self.lines[i] for i in seed[:3])
        determinant = _det(a, b, c)
        corrections = [_det(residual, b, c), _det(a, residual, c), _det(a, b, residual)]
        jumps = [0] * len(target)
        for i in extra:
            jumps[i] = abs(determinant) * target[i]
        for i, correction in zip(seed, corrections):
            jumps[i] = _sign(determinant) * correction
        # A large positive multiple of the seed restores its strict signs.
        scale = 1 + max(abs(jumps[i]) // abs(v) for i, v in zip(seed, relation))
        for i, v in zip(seed, relation):
            jumps[i] += scale * direction * v
        return jumps

    def heights(self, word):
        """Return rational heights (first three zero), or None for an impossible word."""
        n = len(self.points)
        if len(word) != n:
            raise ValueError("the word needs one sign per ring position")
        runs = _runs(word)
        if not runs:
            return [Fraction(0)] * n
        # A volume is the jump times two oriented projected triangle areas.
        target = [factor * {"+": 1, "-": -1, "0": 0}[sign]
                  for sign, factor in zip(word, self.turn_products)]
        occupied = [i for i, value in enumerate(target) if value]
        jumps = (self._uniform_jumps(target, occupied, runs) if self.uniform
                 else self._covered_jumps(target, occupied))
        if jumps is None:
            return None
        divisor = gcd(*jumps)
        jumps = [v // divisor for v in jumps]

        # Plane f_i interpolates the projected triple i,i+1,i+2. The next
        # plane agrees along their common edge. Dependence closes the cycle.
        plane = [0, 0, 0]
        heights = []
        for point, line, jump in zip(self.points, self.lines, jumps):
            heights.append(Fraction(_dot(plane, point), point[2]))
            plane = [v + jump * a for v, a in zip(plane, line)]
        return heights


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word", help="one sign per vertex (use -- before a leading minus)")
    parser.add_argument("--polygon", type=Path, help='JSON array of [x,y] pairs, e.g. [1,"2/3"]')
    args = parser.parse_args()
    try:
        points = read_polygon(args.polygon) if args.polygon else rational_polygon(len(args.word))
        ring = Ring(points)
        heights = ring.heights(args.word)
    except (OSError, ValueError, ZeroDivisionError, TypeError) as error:
        parser.error(str(error))
    result = {"word": args.word, "feasible": heights is not None}
    if heights is not None:
        result["vertices"] = [[str(Fraction(x, w)), str(Fraction(y, w)), str(z)]
                              for (x, y, w), z in zip(ring.points, heights)]
    print(json.dumps(result))


if __name__ == "__main__":
    main()
