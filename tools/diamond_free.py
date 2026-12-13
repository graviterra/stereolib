"""Choose terminal methyl positions and rotations with strict clearance.

The carbon framework uses the diamond lattice, CC 154 pm and CH 109 pm.
Only methyl H may turn. The question is existence above sqrt(106968/3)
pm, retaining every prescribed indexed sign. The algorithm deletes leaves
once, recognizes the remaining box, and matches available face positions.
"""

import argparse
import json
from collections import deque
from itertools import combinations, product
from math import sqrt
from pathlib import Path

import diamond_geometry as g
from diamond_rotor import group, separation, times
from exact_cover import read_json

PHASE = 15


def methyl(x, a, m):
    """Phase m about the oriented bond x to a, tan(angle/2) = sqrt(3)m/60."""
    s = 1 - 2 * sum(x)
    axis = g.neighbors(x).index(a)
    den, coords = group(times(g.xyz(x), 154 * s), axis, m * s)
    return den, tuple(times(h, s) for h in coords)


def fixed(q, r):
    return 1, (g.hydrogen(q, r),)


def near_leaf_cases():
    """All possible local environments around one terminal, up to symmetry."""
    x = (0,) * 4
    a = g.neighbors(x)[0]
    for y in product(range(-2, 3), repeat=4):
        if sum(y) not in (0, 1) or y == x or sum(t * t for t in y) > 5:
            continue
        for b in (None, *g.neighbors(y)):
            # b is None for a fixed H on a core carbon y, otherwise
            # b is the core neighbour of terminal y.
            core = g.hull({a, b if b is not None else y})
            if x in core or (b is not None and y in core):
                continue
            pts = core | {x, y}
            if sum(q in pts for q in g.neighbors(x)) != 1:
                continue
            if b is not None and sum(q in pts for q in g.neighbors(y)) != 1:
                continue
            ends = [v for _, v in g.vacancies(pts)]
            if len(set(ends)) != len(ends):
                continue
            if b is not None:
                yield x, a, y, b, None
            else:
                for r in g.neighbors(y):
                    if r not in pts:
                        yield x, a, y, None, r


def face_contacts(p, slot, core):
    """Other sites in the same boundary layer at lattice distance two."""
    return {
        q
        for b in g.neighbors(p)
        if b in core
        for q in g.neighbors(b)
        if q != p and q in core and q[slot] == p[slot]
    }


def clearance_table(m=PHASE):
    """Finite reduction for the constructive direction. Integer comparisons."""
    table = {}
    for x, a, y, b, r in near_leaf_cases():
        for i in (-m, m):
            ha = methyl(x, a, i)
            if b is None:
                d = separation(ha, fixed(y, r))
                marked = (
                    y in face_contacts(a, 0, g.hull({a, y})) and r == g.neighbors(y)[0]
                )
                key = "contact" if marked else "other"
                if marked:
                    both = sorted((d, separation(methyl(x, a, -i), fixed(y, r))))
                    if not both[0] < g.GAUCHE < both[1]:
                        raise ArithmeticError("one rotation sense required")
                    d = both[1]
                values = [d]
            else:
                key = "methyl"
                values = [separation(ha, methyl(y, b, j)) for j in (-m, m)]
            table.setdefault(key, []).extend(values)
    return {
        k: {
            "tests": len(values),
            "min_scaled": str(min(values)),
            "pm": sqrt(min(values) / 3),
        }
        for k, values in table.items()
    }


def match(edges):
    """Augment from each terminal atom to an unused slot (or a shared slot pair)."""
    owner = {}
    assigned = {}
    for root in edges:
        parent = {}
        seen = {root}
        queue = deque([root])
        end = None
        while queue and end is None:
            v = queue.popleft()
            for resource in edges[v]:
                if resource in parent:
                    continue
                parent[resource] = v
                if resource not in owner:
                    end = resource
                    break
                other = owner[resource]
                if other not in seen:
                    seen.add(other)
                    queue.append(other)
        if end is None:
            return None
        while end is not None:
            u = parent[end]
            owner[end] = u
            previous = assigned.get(u)
            assigned[u] = end
            end = previous
    return assigned


def local_hand(p, points):
    return str(int(g.orientation(g.xyz(p), [g.xyz(q) for q in points]) < 0))


def complete(adj, word, base):
    core = set(base.values())
    edges = {}
    ends = {}
    for u, p in base.items():
        leaves = [v for v in adj[u] if v not in base]
        if not leaves:
            continue
        options = {}
        for k, x in enumerate(g.neighbors(p)):
            if x in core:
                continue
            near = face_contacts(p, k, core)
            if len(near) > 1:
                continue
            if (
                len(leaves) == 1
                and word[u] in "01"
                and local_hand(p, [base.get(v, x) for v in adj[u]]) != word[u]
            ):
                continue
            # Even a partner that cannot accept a leaf still supplies a fixed H.
            key = (k, tuple(sorted({p} | near)))
            phase = PHASE
            if near:
                q = next(iter(near))
                h = fixed(q, g.neighbors(q)[k])
                if separation(methyl(x, p, phase), h) <= g.GAUCHE:
                    phase = -phase
            options[key] = (x, phase)
        for v in leaves:
            edges[v] = options
        ends[u] = leaves
    assignment = match(edges)
    if assignment is None:
        return None
    pts = [base.get(i) for i in range(len(adj))]
    phases = [0] * len(adj)
    for v, key in assignment.items():
        pts[v], phases[v] = edges[v][key]
    for u, leaves in ends.items():
        if (
            len(leaves) >= 2
            and word[u] in "01"
            and local_hand(pts[u], [pts[v] for v in adj[u]]) != word[u]
        ):
            i, j = leaves[:2]
            pts[i], pts[j] = pts[j], pts[i]
            phases[i], phases[j] = phases[j], phases[i]
    actual = g.signs(pts, adj)
    if any(b in "01" and b != c for b, c in zip(word, actual, strict=True)):
        return None
    return pts, phases


def measure(adj, points, phases):
    """Independent full H-pair scan of one witness, returning 3 times pm squared."""
    sites = set(points)
    if len(sites) != len(adj) or g.ports(points) != list(map(sorted, adj)):
        raise ArithmeticError("witness graph mismatch")
    ends = g.vacancies(points)
    if len({q for _, q in ends}) != len(ends):
        raise ArithmeticError("shared vacancy")
    groups = []
    for i, p in enumerate(points):
        if len(adj[i]) == 1:
            groups.append(methyl(p, points[adj[i][0]], phases[i]))
        elif len(adj[i]) < 4:
            groups.append(
                (1, tuple(g.hydrogen(p, r) for r in g.neighbors(p) if r not in sites))
            )
    return min((separation(u, v) for u, v in combinations(groups, 2)), default=None)


def solve(adj, word=None):
    g.validate(adj)
    if word is None:
        word = "".join("?" if len(row) > 2 else "-" for row in adj)
    if (
        not isinstance(word, str)
        or len(word) != len(adj)
        or any(
            c not in ("01?" if len(row) > 2 else "-")
            for row, c in zip(adj, word, strict=True)
        )
    ):
        raise ValueError("expected 0/1/? at junctions, - elsewhere")

    def result(points, phases):
        d = measure(adj, points, phases)
        if d is not None and d <= 3 * 195**2:
            raise ArithmeticError("insufficient separation")
        return {
            "consistent": True,
            "coordinates": points,
            "word": g.signs(points, adj),
            "methyl_phase": phases,
            "min_scaled": str(d) if d is not None else None,
            "min_pm": sqrt(d / 3) if d is not None else None,
        }

    if len(adj) <= 2:
        return result(g.recognize(adj), [0] * len(adj))
    index = {i: j for j, i in enumerate(i for i, row in enumerate(adj) if len(row) > 1)}
    graph = [[index[j] for j in adj[i] if j in index] for i in index]
    core = g.recognize(graph)
    if core is None:
        return {"consistent": False, "reason": "core is not a box"}
    for sites in (core, [(b, a, c, d) for a, b, c, d in core]):
        got = complete(adj, word, dict(zip(index, sites, strict=True)))
        if got is not None:
            return result(*got)
    return {
        "consistent": False,
        "reason": "no compatible matching in either orientation",
    }


def all_words(adj, word=None):
    """All indexed junction readings with strict clearance, grouped by allowed flips."""
    result = solve(adj, word)
    if not result["consistent"]:
        return {**result, "words": []}
    points = result["coordinates"]
    sites = [points[i] for i, row in enumerate(adj) if len(row) > 1]
    active = sum(w > 0 for w in g.bounds(sites)[1]) if sites else 0
    blocks = {}
    for i, row in enumerate(adj):
        if len(row) < 3:
            continue
        leaves = sum(len(adj[j]) == 1 for j in row)
        if leaves >= 2:
            key = ("free", i)
        elif active < 3:
            # Only a five-site path has two eligible internal sites
            # in one layer whose slots conflict.
            key = ("layer", sum(points[i])) if len(sites) == 5 else ("free", i)
        else:
            key = ("core",)
        blocks.setdefault(key, []).append(i)
    if len(blocks) > 4:
        raise ArithmeticError("too many independent junctions")
    groups = list(blocks.values())
    mobile = [
        block for block in groups if word is None or all(word[i] == "?" for i in block)
    ]
    words = []
    for mask in range(1 << len(mobile)):
        signs = list(result["word"])
        for j, block in enumerate(mobile):
            if (mask >> j) & 1:
                for i in block:
                    signs[i] = str(1 - int(signs[i]))
        words.append("".join(signs))
    return {**result, "independent_flips": mobile, "words": sorted(words)}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("graph", type=Path, help="ordered zero-based carbon neighbour lists")
    p.add_argument("--word", help="0/1 or ? at junctions, - elsewhere")
    args = p.parse_args()
    try:
        print(json.dumps(all_words(read_json(args.graph), args.word), indent=2))
    except (ValueError, OSError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
