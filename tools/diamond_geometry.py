"""Recognize saturated, exactly staggered hydrocarbon skeletons above the sharp gap.

Input JSON is the ordered list of carbon neighbour lists, zero-based, with
implicit H last at degree three. Only the Python standard library is used.
Coordinates lie on two layers of Z^4. An omitted carbon neighbour is a
hydrogen direction. All H-H distances here exclude pairs on the same carbon.
"""

import argparse
import json
from collections import Counter, deque
from itertools import combinations, permutations, product
from math import comb, sqrt
from pathlib import Path

from diamond_cycle import STEPS, orientation

ONE_GAP, GAUCHE, TRANS, FLOOR = 16200, 106968, 123168, 185816


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def neighbors(p):
    a, b, c, d = p
    k = 1 - 2 * sum(p)
    return (a + k, b, c, d), (a, b + k, c, d), (a, b, c + k, d), (a, b, c, d + k)


def xyz(p):
    """Cartesian numerator for a site. Multiply by 1.54/sqrt(3) Angstrom."""
    return tuple(sum(a * b for a, b in zip(p, row, strict=True)) for row in zip(*STEPS))


def hydrogen(p, q):
    """Cartesian numerator for an attached H. Divide by 100 sqrt(3)."""
    return xyz(tuple(45 * a + 109 * b for a, b in zip(p, q, strict=True)))


def vacancies(points):
    sites = set(points)
    return [(p, q) for p in sorted(sites) for q in neighbors(p) if q not in sites]


def distances(pairs):
    """Full histogram. Quadratic, intended for small exact witnesses."""
    coords = [(p, hydrogen(p, q)) for p, q in pairs]
    return Counter(
        sum((a - b) ** 2 for a, b in zip(x, y, strict=True))
        for (p, x), (q, y) in combinations(coords, 2)
        if p != q
    )


def ports(points):
    idx = {p: i for i, p in enumerate(points)}
    return [sorted(idx[q] for q in neighbors(p) if q in idx) for p in points]


def bounds(points):
    if not points:
        raise ValueError("empty point set")
    cols = list(zip(*points, strict=True))
    lo = tuple(map(min, cols))
    return lo, tuple(max(c) - a for a, c in zip(lo, cols, strict=True)), -sum(lo)


def box_size(widths, r):
    """Coefficient of (1+t) prod_i (1+t+...+t^w_i) at r+1."""

    def count(s):
        return sum(
            (-1) ** k * comb(s - t + 3, 3)
            for k in range(5)
            for sub in combinations(widths, k)
            if (t := sum(sub) + k) <= s
        )

    return count(r) + count(r + 1)


def box(widths, r):
    """Generate the two levels, translated so their sums are 0 and 1."""
    a, b, c, d = widths
    for i in range(max(0, r - b - c - d), min(a, r + 1) + 1):
        for j in range(max(0, r - i - c - d), min(b, r + 1 - i) + 1):
            for k in range(max(0, r - i - j - d), min(c, r + 1 - i - j) + 1):
                for l in (r - i - j - k, r + 1 - i - j - k):
                    if 0 <= l <= d:
                        yield i - r, j, k, l


def hull(points, level=0):
    """Smallest box in layers level and level+1 containing the sites."""
    lo, w, r = bounds(points)
    shift = add(lo, (r + level, 0, 0, 0))
    return {add(p, shift) for p in box(w, r + level)}


def cell_path(word):
    """A face-fusion path or three branches Y on the dual diamond lattice."""
    v = (0, 0, 0, -1)

    def around(v):
        return [add(w, (-2, 0, 0, 0)) for w in neighbors(add(v, (2, 0, 0, 0)))]

    if word == "Y":
        return {v, *around(v)[:3]}
    cells = {v}
    for i in word:
        if i not in "1234":
            raise ValueError("directions are 1 through 4")
        v = around(v)[int(i) - 1]
        cells.add(v)
    return cells


CORNERS = tuple(product((0, 1), repeat=4))


def cages(cells):
    return {p for v in cells for b in CORNERS if sum(p := add(v, b)) in (0, 1)}


def complete_cells(points):
    """All contained adamantane cells, including ones omitted in the input."""
    sites = set(points)
    possible = {
        v
        for p in sites
        for b in CORNERS
        if sum(v := tuple(x - y for x, y in zip(p, b, strict=True))) in (-2, -1)
    }
    return {v for v in possible if cages([v]) <= sites}


def distance_row(adj, root):
    d = [-1] * len(adj)
    todo = deque([root])
    d[root] = 0
    while todo:
        u = todo.popleft()
        for v in adj[u]:
            if d[v] < 0:
                d[v] = d[u] + 1
                todo.append(v)
    return d


def validate(adj):
    if not isinstance(adj, (list, tuple)) or not adj:
        raise ValueError("expected a nonempty list of neighbour lists")
    n = len(adj)
    for u, row in enumerate(adj):
        if (
            not isinstance(row, (list, tuple))
            or len(row) > 4
            or any(type(i) is not int or not 0 <= i < n for i in row)
            or u in row
            or len(set(row)) != len(row)
        ):
            raise ValueError("expected simple graph of maximum degree four")
    if any(u not in adj[v] for u, row in enumerate(adj) for v in row):
        raise ValueError("missing reverse neighbour")
    if -1 in distance_row(adj, 0):
        raise ValueError("disconnected skeleton")


def recognize(adj):
    """Recover a box up to a lattice symmetry or return None.

    Orient all edges using one bipartition. For each edge keep the half
    closer to its upper endpoint. Group comparable cuts by axis.
    """
    validate(adj)
    dist = [distance_row(adj, i) for i in range(len(adj))]
    layer = [d % 2 for d in dist[0]]
    cuts = set()
    for i, row in enumerate(adj):
        for j in row:
            if layer[i] == layer[j]:
                return None
            if layer[i] == 0:
                cuts.add(frozenset(k for k, d in enumerate(dist) if d[i] > d[j]))
    chains = []
    for cut in sorted(cuts, key=lambda s: (len(s), sorted(s))):
        hits = [col for col in chains if col[-1] < cut]
        if len(hits) > 1:
            return None
        if hits:
            hits[0].append(cut)
        else:
            if len(chains) == 4:
                return None
            chains.append([cut])
    chains.extend([] for _ in range(4 - len(chains)))
    coords = [
        tuple(sum(i in s for s in col) for col in chains) for i in range(len(adj))
    ]
    r = sum(coords[0])
    if any(sum(p) != r + l for p, l in zip(coords, layer, strict=True)):
        return None
    pts = [add(p, (-r, 0, 0, 0)) for p in coords]
    if len(set(pts)) != len(adj) or ports(pts) != list(map(sorted, adj)):
        return None
    _, w, r = bounds(pts)
    return pts if box_size(w, r) == len(adj) else None


def signs(points, adj):
    coords = list(map(xyz, points))
    return "".join(
        "-"
        if len(row) < 3
        else str(int(orientation(coords[i], [coords[j] for j in row]) < 0))
        for i, row in enumerate(adj)
    )


def motions(points):
    """Site permutation and determinant of every preserving lattice motion.

    Keep the determinant even when two lifts agree on all carbon sites.
    A missing axis still acts on the directions of the hydrogens.
    """
    lo, w, r = bounds(points)
    norm = [tuple(x - a for x, a in zip(p, lo, strict=True)) for p in points]
    idx = {p: i for i, p in enumerate(norm)}
    for perm in permutations(range(4)):
        if any(w[i] != w[j] for i, j in enumerate(perm)):
            continue
        sign = (-1) ** sum(i > j for i, j in combinations(perm, 2))
        for inv in (False, True):
            if inv and 2 * r + 1 != sum(w):
                continue
            images = [tuple(w[j] - p[j] if inv else p[j] for j in perm) for p in norm]
            if all(q in idx for q in images):
                yield tuple(idx[q] for q in images), -sign if inv else sign


def classify(adj, word=None):
    pts = recognize(adj)
    if word is not None and (
        not isinstance(word, str)
        or len(word) != len(adj)
        or any(
            c not in ("01?" if len(row) >= 3 else "-")
            for row, c in zip(adj, word, strict=True)
        )
    ):
        raise ValueError("use 0, 1 or ? at junctions and - elsewhere")
    if pts is None:
        return {"box": False, "consistent": False}
    _, w, r = bounds(pts)
    first = signs(pts, adj)
    other = first.translate(str.maketrans("01", "10"))
    choices = sorted(
        {
            v
            for v in (first, other)
            if word is None or all(x in ("?", y) for x, y in zip(word, v, strict=True))
        }
    )
    if choices and first not in choices:
        pts = [(b, a, c, d) for a, b, c, d in pts]
        first = signs(pts, adj)
        _, w, r = bounds(pts)
    return {
        "box": True,
        "consistent": bool(choices),
        "words": choices,
        "coordinates": pts if choices else None,
        "coordinate_word": first if choices else None,
        "widths": w,
        "lower_sum": r,
        "chiral": len(set(w)) == 4 and 2 * r + 1 != sum(w),
    }


def profile(points):
    pts = sorted(points)
    adj = ports(pts)
    info = classify(adj)
    sym = list(motions(pts))
    hyd = vacancies(pts)
    hist = distances(hyd)
    _, w, r = bounds(pts)
    return {
        "C": len(pts),
        "H": len(hyd),
        "cycles": sum(map(len, adj)) // 2 - len(pts) + 1,
        "box": info["box"],
        "widths": sorted(w),
        "lower_sum": min(r, sum(w) - 1 - r),
        "added": box_size(w, r) - len(pts),
        "cells": len(complete_cells(pts)),
        "isometries": len(sym),
        "chiral": all(det == 1 for _, det in sym),
        "minimum": min(hist, default=None),
        "angstrom": sqrt(min(hist) / 30000) if hist else None,
        "one_gap": hist[ONE_GAP],
        "gauche": hist[GAUCHE],
        "trans": hist[TRANS],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("graph", type=Path, nargs="?")
    group.add_argument("--cells", help='fusion word e.g. 123, Y or "" for adamantane')
    parser.add_argument(
        "--word", help="0 or 1 for determinant + or -, ? unspecified, - elsewhere"
    )
    args = parser.parse_args()
    try:
        if args.graph:
            result = classify(json.loads(args.graph.read_text()), args.word)
        else:
            if args.word is not None:
                parser.error("--word requires a graph")
            result = profile(cages(cell_path(args.cells)))
        print(json.dumps(result, indent=2))
    except (OSError, ValueError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
