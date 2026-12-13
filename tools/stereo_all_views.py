"""Determine all possible local hand changes over *every* viewing axis.

Input is a connected graph with integer xyz triples (one common scale),
undirected edges [u,v] and optional sites (vertex indices at which an ordered
triple of incident vectors spans space). By default use every such vertex.
Preserve a labelled orthographic projection, all bond lengths and all bond
angles. Do not impose nonbonded exclusions or energy. A site's sign records
reversal of its local oriented volume relative to the input. It can represent
a CIP change when the ranked ligand order remains fixed.

Directions are nonzero integer covectors up to scale, with opposite
directions identified. A circle excludes its intersections with the other
circles and any separately tested axes. The output gives an optimal fixed
panel of sites and witnesses for its irreducible constraints. No tolerance
or random directions are used. Degenerate instances can cost exponential
time in simultaneous disconnected components and in panel search.
"""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from itertools import combinations
from math import gcd
from pathlib import Path

from exact_cover import read_json

ZERO = (0, 0, 0)


def sub(a, b):
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def canonical(v):
    divisor = gcd(*v)
    if divisor == 0:
        raise ValueError("expected nonzero direction")
    if next(x for x in v if x) < 0:
        divisor = -divisor
    return tuple(x // divisor for x in v)


def bits(mask):
    while mask:
        last = mask & -mask
        yield last.bit_length() - 1
        mask -= last


class Framework:
    def __init__(self, data):
        if type(data) is not dict or set(data) - {"xyz", "edges", "sites"}:
            raise ValueError("expected xyz, edges and optionally sites")
        xyz = data.get("xyz")
        if (
            type(xyz) is not list
            or not xyz
            or any(
                type(p) is not list or len(p) != 3 or any(type(k) is not int for k in p)
                for p in xyz
            )
        ):
            raise ValueError("expected a nonempty list of integer coordinate triples")
        self.xyz = [tuple(p) for p in xyz]
        n = len(xyz)
        self.adj = [[] for _ in xyz]
        self.edges = []
        self.directions = defaultdict(list)
        if type(data.get("edges")) is not list:
            raise ValueError("expected an edge list")
        seen = set()
        for j, e in enumerate(data["edges"]):
            if (
                type(e) is not list
                or len(e) != 2
                or any(type(i) is not int or not 0 <= i < n for i in e)
            ):
                raise ValueError("expected valid zero-based atom pairs")
            u, v = sorted(e)
            if (u, v) in seen or self.xyz[u] == self.xyz[v]:
                raise ValueError("repeated or zero-length bond")
            seen.add((u, v))
            self.edges.append((u, v))
            self.adj[u].append((v, j))
            self.adj[v].append((u, j))
            self.directions[canonical(sub(xyz[u], xyz[v]))].append(j)
        self.tree = []
        self.chords = []
        reached = {0}
        queue = [0]
        used = set()
        for i in queue:
            for k, j in self.adj[i]:
                if j in used:
                    continue
                used.add(j)
                if k in reached:
                    self.chords.append((i, k))
                else:
                    self.tree.append((i, k))
                    reached.add(k)
                    queue.append(k)
        if len(reached) != n:
            raise ValueError("graph must be connected")

        def full_rank(i):
            if len(self.adj[i]) < 3:
                return False
            vectors = [sub(xyz[k], xyz[i]) for k, _ in self.adj[i]]
            for v in vectors[1:]:
                normal = cross(vectors[0], v)
                if normal != ZERO:
                    return any(dot(normal, w) for w in vectors)
            return False

        sites = (
            data["sites"] if "sites" in data else [i for i in range(n) if full_rank(i)]
        )
        if (
            type(sites) is not list
            or any(type(s) is not int or not 0 <= s < n for s in sites)
            or len(set(sites)) != len(sites)
            or ("sites" in data and not all(map(full_rank, sites)))
        ):
            raise ValueError("sites must be distinct vertices with local rank three")
        self.sites = tuple(sorted(sites))
        self.site_mask = sum(1 << i for i in sites)

    def blocks(self, flat):
        """Nonisolated components after dropping edges with zero depth."""
        unseen = [True] * len(self.xyz)
        groups = []
        for i, adj in enumerate(self.adj):
            if not unseen[i] or all(j in flat for _, j in adj):
                continue
            unseen[i] = False
            queue = [i]
            for u in queue:
                for v, j in self.adj[u]:
                    if unseen[v] and j not in flat:
                        unseen[v] = False
                        queue.append(v)
            groups.append(sum(1 << u for u in queue))
        return groups

    def witnesses(self, flat):
        """Candidate flips modulo global reflection, with residual vectors.

        Integrate the signed edge vectors. On projection onto an eligible
        depth axis, the tree sums are the candidate heights. Cotree
        discrepancies must be perpendicular to that same axis.
        """
        blocks = self.blocks(flat)
        active = sum(blocks)
        yield 0, active, ()
        for m in range(1, 1 << max(0, len(blocks) - 1)):
            flip = sum(blocks[i] for i in bits(m))
            # Use half the difference between input and candidate. It is
            # the vector displacement on reversed bonds and zero elsewhere.
            p = [ZERO] * len(self.xyz)
            for u, v in self.tree:
                p[v] = (
                    sub(p[u], sub(self.xyz[u], self.xyz[v])) if flip >> u & 1 else p[u]
                )
            constraints = []
            for u, v in self.chords:
                expected = (
                    sub(p[u], sub(self.xyz[u], self.xyz[v])) if flip >> u & 1 else p[u]
                )
                if p[v] != expected:
                    constraints.append(sub(p[v], expected))
            yield flip, active, tuple(constraints)

    def lift(self, axis, flip):
        """Exact integer heights scaled by |axis| with atom 0 anchored."""
        src = [dot(axis, p) for p in self.xyz]
        out = [0] * len(src)
        for u, v in self.tree:
            out[v] = out[u] + (src[v] - src[u]) * (-1 if flip >> u & 1 else 1)
        for u, v in self.edges:
            for i in (u, v):
                if out[v] - out[u] != (src[v] - src[u]) * (-1 if flip >> i & 1 else 1):
                    raise ValueError("inconsistent signing")
        return out

    def at(self, axis):
        axis = canonical(axis)
        flat = {j for d, js in self.directions.items() if dot(axis, d) == 0 for j in js}
        return [
            b
            for f, active, cs in self.witnesses(flat)
            if all(dot(axis, c) == 0 for c in cs)
            for b in ([f, active ^ f] if active else [0])
        ]


@dataclass(frozen=True)
class Region:
    kind: str
    axis: tuple
    signs: tuple


def outside(u, forbidden):
    """An integer point in a given plane away from finitely many lines."""
    a = cross(u, (1, 0, 0) if u[1] or u[2] else (0, 1, 0))
    b = cross(u, a)
    for k in range(len(forbidden) + 1):
        trial = canonical(tuple(x + k * y for x, y in zip(a, b, strict=True)))
        if trial not in forbidden:
            return trial
    raise ArithmeticError("failed to choose circle representative")


def regions(fw):
    """One witness per stratum of the exact projective direction space."""
    ds = fw.directions
    for k in range(2 * len(ds) + 1):
        p = (1, k, k * k)
        if all(dot(p, u) for u in ds):
            yield Region("open", p, (0, (1 << len(fw.xyz)) - 1) if ds else (0,))
            break
    pair_axes = defaultdict(set)
    excluded = {u: set() for u in ds}
    for u, v in combinations(ds, 2):
        axis = canonical(cross(u, v))
        pair_axes[axis].update((u, v))
        excluded[u].add(axis)
        excluded[v].add(axis)
    for u, ids in ds.items():
        free = []
        special = defaultdict(list)
        for f, active, cs in fw.witnesses(set(ids)):
            choices = [f, active ^ f] if active else [0]
            # Remove residuals already annihilated on the entire circle.
            axes = {canonical(cross(u, c)) for c in cs if cross(u, c) != ZERO}
            if not axes:
                free.extend(choices)
            elif len(axes) == 1:
                p = next(iter(axes))
                if p not in excluded[u]:
                    special[p].extend(choices)
        yield Region("circle", outside(u, excluded[u] | special.keys()), tuple(free))
        for p, extra in special.items():
            yield Region("closure_point", p, tuple(free + extra))
    for p, lines in pair_axes.items():
        flat = {j for u in lines for j in ds[u]}
        signs = tuple(
            b
            for f, active, cs in fw.witnesses(flat)
            if all(dot(p, c) == 0 for c in cs)
            for b in ([f, active ^ f] if active else [0])
        )
        yield Region("intersection", p, signs)


def minimal(masks):
    """Keep all inclusion-minimal nonempty sets."""
    keep = []
    for s in sorted(set(masks) - {0}, key=lambda x: (x.bit_count(), x)):
        if not any(t & s == t for t in keep):
            keep.append(s)
    return tuple(keep)


def panel(constraints):
    """An exact minimum transversal. It suffices to branch on one unmet row."""
    constraints = minimal(constraints)
    mandatory = sum(s for s in constraints if s.bit_count() == 1)
    rest = tuple(s for s in constraints if not (s & mandatory))
    best = mandatory
    for s in rest:
        if not s & best:
            best |= s & -s
    stack = [(rest, mandatory)]
    while stack:
        rem, picked = stack.pop()
        if not rem:
            if picked.bit_count() < best.bit_count():
                best = picked
            continue
        occupied = 0
        bound = 0
        for s in rem:
            if not s & occupied:
                bound += 1
                occupied |= s
        if bound + picked.bit_count() >= best.bit_count():
            continue
        for j in bits(rem[0]):
            stack.append((tuple(r for r in rem if not (r >> j & 1)), picked | (1 << j)))
    return best


def structural_differences(fw):
    """All generic site differences, independent of coordinates.

    Valid when there are no parallel bonds, any three bond directions
    span space and no disjoint nonbridge pair forming a cut is coplanar.
    Tree-edge fingerprints are the cotree edges crossing the subtree.
    """
    ids = {e: i for i, e in enumerate(fw.edges)}
    subtrees = [1 << v for v in range(len(fw.xyz))]
    parity = [0] * len(subtrees)
    groups = defaultdict(list)
    for k, (a, b) in enumerate(fw.chords):
        parity[a] ^= 1 << k
        parity[b] ^= 1 << k
        groups[1 << k].append((ids[tuple(sorted((a, b)))], 0))
    for u, v in reversed(fw.tree):
        groups[parity[v]].append((ids[tuple(sorted((u, v)))], subtrees[v]))
        subtrees[u] |= subtrees[v]
        parity[u] ^= parity[v]
    moves = {0}
    for code, edges in groups.items():
        if not code:
            moves.update(shore & fw.site_mask for _, shore in edges)
        for (i, a), (j, b) in combinations(edges, 2):
            if not code or not set(fw.edges[i]).isdisjoint(fw.edges[j]):
                moves.add((a ^ b) & fw.site_mask)
    return moves | {fw.site_mask ^ x for x in moves}


def general_position(fw):
    """A sufficient exact test. A failure leaves the view sweep applicable."""
    dirs = fw.directions
    if len(dirs) != len(fw.edges):
        return False
    axes = set()
    for u, v in combinations(dirs, 2):
        p = canonical(cross(u, v))
        if p in axes:
            return False
        axes.add(p)
        e = fw.edges[dirs[u][0]]
        f = fw.edges[dirs[v][0]]
        if set(e).isdisjoint(f) and dot(p, sub(fw.xyz[e[0]], fw.xyz[f[0]])) == 0:
            return False
    return True


def analyse(fw):
    """Compare all pairs in each fibre, separately from the input alone."""
    hist = Counter()
    deltas = {}
    reference = set()
    per_view = {}
    worst_hands = 0
    for region in regions(fw):
        rows = {}
        for flip in region.signs:
            rows.setdefault(flip & fw.site_mask, flip)
        hist[region.kind, len(region.signs), len(rows)] += 1
        reference.update(rows)
        diffs = set()
        for a, b in combinations(rows, 2):
            diff = a ^ b
            diffs.add(diff)
            if diff not in deltas:
                deltas[diff] = (region.axis, rows[a], rows[b])
        frozen = frozenset(diffs)
        if frozen not in per_view:
            per_view[frozen] = panel(diffs).bit_count()
        worst_hands = max(worst_hands, per_view[frozen])
    generic = general_position(fw)
    if generic:
        structural = structural_differences(fw)
        if structural != reference or structural != {0, *deltas}:
            raise ArithmeticError("geometric and graph cuts disagree")
    show = []
    cuts = minimal(deltas)
    for diff in cuts:
        axis, u, v = deltas[diff]
        # Independent check of the two full signings at the chosen axis.
        fw.lift(axis, u)
        fw.lift(axis, v)
        show.append(
            {
                "sites": list(bits(diff)),
                "axis": list(axis),
                "flips": [list(bits(u)), list(bits(v))],
            }
        )
    return {
        "vertices": len(fw.xyz),
        "general_position": generic,
        "bonds": len(fw.edges),
        "sites": list(fw.sites),
        "strata": [
            {"dimension_type": kind, "lifts": lifts, "hand_words": hands, "count": n}
            for (kind, lifts, hands), n in sorted(hist.items())
        ],
        "uniform_panel": list(bits(panel(cuts))),
        "reference_only_panel": list(bits(panel(reference))),
        "worst_per_view_minimum": worst_hands,
        "minimal_differences": show,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument(
        "--axis",
        nargs=3,
        type=int,
        metavar=("X", "Y", "Z"),
        help="enumerate one direction instead, with exact heights scaled by the length of the axis vector",
    )
    args = parser.parse_args()
    fw = Framework(read_json(args.input))
    if args.axis is not None:
        report = [
            {
                "reversed_sites": list(bits(b & fw.site_mask)),
                "depth_numerators": fw.lift(args.axis, b),
            }
            for b in fw.at(args.axis)
        ]
    else:
        report = analyse(fw)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
