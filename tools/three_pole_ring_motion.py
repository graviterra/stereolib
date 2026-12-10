"""Straight-edge motion with three labelled base sites and n labelled apices.

Every apex is bonded to each base site and must remain off their common
plane. No other edges or local constraints are imposed. Rational Cartesian
input uses JSON with "base" (three rows) and "apices" (any number of rows).
"""

import json
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise, permutations
from operator import index
from pathlib import Path


def _point(row):
    if len(row) != 3:
        raise ValueError("expected a 3-vector")
    return tuple(
        Fraction(x) if isinstance(x, (str, Fraction)) else Fraction(index(x))
        for x in row
    )


def _sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def _dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def _cross(a, b):
    return (
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    )


def votes(base, apices):
    """Return side signs and three rational scores per labelled apex."""
    if len(base) != 3:
        raise ValueError("three ordered base sites required")
    o, p, q = map(_point, base)
    e, f = _sub(p, o), _sub(q, o)
    n = _cross(e, f)
    den = _dot(n, n)
    if not den:
        raise ValueError("base sites must be affinely independent")
    sides, scores = [], []
    for row in apices:
        v = _sub(_point(row), o)
        h = _dot(v, n) / den
        if not h:
            raise ValueError("apex lies in the base plane")
        x = _dot(v, _cross(f, n)) / den
        y = _dot(v, _cross(n, e)) / den
        scores.append(tuple(t / abs(h) for t in (1 - x - y, x, y)))
        sides.append(1 if h > 0 else -1)
    return tuple(sides), tuple(scores)


def endpoint(base, apices):
    """Read both ordered triples of ranks, resolving only harmless ties."""
    sides, scores = votes(base, apices)
    chambers = []
    for side in (-1, 1):
        members = tuple(i for i, s in enumerate(sides) if s == side)
        for i, j in combinations(members, 2):
            if sorted(_sub(scores[i], scores[j]))[1] == 0:
                raise ValueError(f"contact between spokes at apices {i} and {j}")
        chambers.append(
            tuple(
                tuple(sorted(members, key=lambda i: (scores[i][k], i)))
                for k in range(3)
            )
        )
    return sides, tuple(chambers)


def neighbors(orders):
    """One admissible adjacent exchange among three total orders."""
    ranks = [{x: i for i, x in enumerate(order)} for order in orders]
    for k, order in enumerate(orders):
        alpha, beta = ranks[(k + 1) % 3], ranks[(k + 2) % 3]
        for i in range(len(order) - 1):
            a, b = order[i : i + 2]
            if (alpha[a] < alpha[b]) == (beta[a] < beta[b]):
                changed = (*order[:i], b, a, *order[i + 2 :])
                yield (*orders[:k], changed, *orders[k + 1 :])


def one_side_name(orders):
    """Unique majority-sorted triple for the component, in quadratic time.

    In each ballot swap a consecutive pair that disagrees with the majority.
    Different choices give the same result. This does not globally sort by
    the majority, which can contain directed cycles.
    """
    if len(orders) != 3:
        raise ValueError("expected three orders")
    labels = set(orders[0])
    if any(set(row) != labels or len(row) != len(labels) for row in orders):
        raise ValueError("orders must permute the same distinct labelled apices")
    ranks = [{x: i for i, x in enumerate(order)} for order in orders]

    def prefers(a, b):
        return sum(rank[a] < rank[b] for rank in ranks) >= 2

    normal = []
    for row in orders:
        ballot = list(row)
        i = 0
        while i + 1 < len(ballot):
            if prefers(ballot[i], ballot[i + 1]):
                i += 1
            else:
                ballot[i], ballot[i + 1] = ballot[i + 1], ballot[i]
                i = max(0, i - 1)
        normal.append(tuple(ballot))
    return tuple(normal)


def component(base, apices):
    """Exact complete endpoint name under the specified vertex correspondence."""
    sides, chambers = endpoint(base, apices)
    return sides, tuple(one_side_name(o) for o in chambers)


def _canonical_scores(chambers, count):
    scores = [[0, 0, 0] for _ in range(count)]
    for orders in chambers:
        for k, ballot in enumerate(orders):
            for rank, site in enumerate(ballot, 1):
                scores[site][k] = rank
    return scores


def cartesian(base, side, scores):
    """Invert one side's chart for an ordered noncollinear base."""
    base = tuple(map(_point, base))
    normal = _cross(_sub(base[1], base[0]), _sub(base[2], base[0]))
    total = sum(scores)
    if len(scores) != 3 or total <= 0 or side not in (-1, 1) or not any(normal):
        raise ValueError("invalid three-pole chart")
    return tuple(
        (sum(x * p[k] for x, p in zip(scores, base, strict=True)) + side * normal[k])
        / total
        for k in range(3)
    )


def path_to_canonical(base, apices, time):
    """An exact point on the embedded path to the component's rank representative.

    The base is fixed, and the scores vary linearly. Each Cartesian apex traces
    its own straight segment with a rational parameterization.
    """
    t = Fraction(time) if isinstance(time, (str, Fraction)) else Fraction(index(time))
    if not 0 <= t <= 1:
        raise ValueError("path parameter must lie in [0,1]")
    sides, names = component(base, apices)
    _, initial = votes(base, apices)
    target = _canonical_scores(names, len(apices))
    return tuple(
        cartesian(base, s, [(1 - t) * a + t * b for a, b in zip(u, v, strict=True)])
        for s, u, v in zip(sides, initial, target, strict=True)
    )


def colour_name(state, base_colours, apex_colours):
    """Forget input numbering while retaining the base/apex roles and site colours.

    The two colour arrays contain strings. The geometry of the four-ligand
    tetrahedron at an unmarked base site is not constrained in this model.
    """
    sides, chambers = state
    if len(base_colours) != 3 or len(apex_colours) != len(sides):
        raise ValueError("one colour per base site and apex required")
    if not all(isinstance(c, str) for c in (*base_colours, *apex_colours)):
        raise ValueError("site colours must be strings")
    keys = []
    for perm in permutations(range(3)):
        odd = sum(a > b for a, b in combinations(perm, 2)) % 2
        sides_read = []
        for orders in reversed(chambers) if odd else chambers:
            first = orders[perm[0]]
            label = {x: i for i, x in enumerate(first)}
            sides_read.append(
                (
                    tuple(apex_colours[x] for x in first),
                    tuple(tuple(label[x] for x in orders[k]) for k in perm[1:]),
                )
            )
        keys.append((tuple(base_colours[i] for i in perm), tuple(sides_read)))
    return min(keys)


def majority(orders):
    """Bit i is 1 when at least two orders put the smaller label first in pair i."""
    pairs = tuple(combinations(sorted(orders[0]), 2))
    signs = [_mask(o, pairs) for o in orders]
    return (signs[0] & signs[1]) | (signs[0] & signs[2]) | (signs[1] & signs[2])


def _mask(order, pairs):
    rank = {a: i for i, a in enumerate(order)}
    return sum(1 << i for i, (a, b) in enumerate(pairs) if rank[a] < rank[b])


def census(n):
    """Counts for all (n!)³ generic labelled order triples on one side."""
    if n < 0:
        raise ValueError("negative number of apices")
    pts = tuple(range(n))
    pairs = tuple(combinations(pts, 2))
    orders = tuple(permutations(pts))
    number = {o: i for i, o in enumerate(orders)}
    size = len(orders)
    mask = [_mask(o, pairs) for o in orders]
    moves = []
    for i, o in enumerate(orders):
        adj = [number[(*o[:j], o[j + 1], o[j], *o[j + 2 :])] for j in range(n - 1)]
        moves.append([(v, mask[i] ^ mask[v]) for v in adj])
    visited = bytearray(size**3)
    component_sizes = Counter()
    components_per_tournament = Counter()
    for start in range(len(visited)):
        if visited[start]:
            continue
        count = 0
        stack = [start]
        visited[start] = 1
        a, rem = divmod(start, size * size)
        b, c = divmod(rem, size)
        m0, m1, m2 = mask[a], mask[b], mask[c]
        tournament = (m0 & m1) | (m1 & m2) | (m0 & m2)
        while stack:
            u = stack.pop()
            count += 1
            a, rem = divmod(u, size * size)
            b, c = divmod(rem, size)
            m0, m1, m2 = mask[a], mask[b], mask[c]
            for idx, step, disagree in (
                (a, size * size, m1 ^ m2),
                (b, size, m0 ^ m2),
                (c, 1, m0 ^ m1),
            ):
                for v, bit in moves[idx]:
                    if bit & disagree:
                        continue
                    j = u + step * (v - idx)
                    if not visited[j]:
                        visited[j] = 1
                        stack.append(j)
        components_per_tournament[tournament] += 1
        component_sizes[count] += 1
    return dict(sorted(component_sizes.items())), dict(
        sorted(components_per_tournament.items())
    )


def component_count(n):
    """Count terminal triples with first order fixed, then restore all n! labels.

    This count uses the normal-form theorem, independently of the chamber BFS.
    Its direct enumeration takes O((n!)^2) pairs of permutations.
    """
    if n < 0:
        raise ValueError("negative number of apices")
    pts = tuple(range(n))
    pairs = tuple(combinations(pts, 2))
    pairbit = {p: 1 << i for i, p in enumerate(pairs)}
    full = (1 << len(pairs)) - 1
    adj_identity = sum(pairbit[i, i + 1] for i in range(n - 1))
    ballots = []
    for o in permutations(pts):
        inversions = full ^ _mask(o, pairs)
        descent = sum(pairbit[y, x] for x, y in pairwise(o) if x > y)
        ballots.append((inversions, descent))
    # With the first ballot increasing, the majority reverses precisely the
    # pairs inverted by BOTH remaining ballots. A terminal ballot's adjacent
    # descents must thus also be inversions in the other nonidentity ballot.
    total = 0
    for b, descend_b in ballots:
        no_c = b & adj_identity
        total += sum(
            not (c & no_c)
            and (c & descend_b) == descend_b
            and (b & descend_c) == descend_c
            for c, descend_c in ballots
        )
    return total * len(ballots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    args = parser.add_mutually_exclusive_group(required=True)
    args.add_argument("--record", type=Path)
    args.add_argument("--census", type=int)
    args.add_argument("--count", type=int)
    parsed = parser.parse_args()
    if parsed.record is not None:
        rec = json.loads(parsed.record.read_text())
        print(json.dumps(component(rec["base"], rec["apices"])))
    elif parsed.count is not None:
        print(component_count(parsed.count))
    else:
        sizes, fibres = census(parsed.census)
        print(
            json.dumps(
                {
                    "components": sum(sizes.values()),
                    "component_size_distribution": sizes,
                    "components_per_tournament_distribution": dict(
                        Counter(fibres.values())
                    ),
                }
            )
        )
