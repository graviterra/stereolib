"""Exact comparison of two localized molecular records under one common atom map.

For each unsigned isomorphism multiply (1 + s*z) over the signed sites,
where s is +1 for a match and -1 for a reversal. Sum these polynomials,
factoring the maps at bridges. A second integer counts exact matches, even
when only a short series is needed. The root sign of a branch, and its
exchange with other branches, are evaluated together.

The default compares a record with its mirror. Inputs use the frame-1
domain. No geometry, CIP assignment or sample frequencies are inferred.
Cost may be exponential inside a highly symmetric block or for many
repeated disconnected components. An exceeded block budget raises an error.
"""

import argparse
import json
from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import permutations, product
from pathlib import Path

import igraph
from frame_orbit import _relative_ports
from stereo_frame_key import molecular_key


@dataclass(frozen=True)
class Total:
    matches: int
    coeff: tuple[int, ...]


ZERO = Total(0, ())
ONE = Total(1, (1,))


def plus(a, b):
    if len(a.coeff) < len(b.coeff):
        a, b = b, a
    if not b.coeff:
        return a
    row = list(a.coeff)
    for i, v in enumerate(b.coeff):
        row[i] += v
    return Total(a.matches + b.matches, tuple(row))


def times(a, b, limit):
    if not a.coeff or not b.coeff:
        return ZERO
    if a == ONE:
        return b
    if b == ONE:
        return a
    out = [0] * min(limit + 1, len(a.coeff) + len(b.coeff) - 1)
    for i, x in enumerate(a.coeff):
        if x:
            for j, y in enumerate(b.coeff[: len(out) - i]):
                out[i + j] += x * y
    return Total(a.matches * b.matches, tuple(out))


def power(a, n, limit):
    out = ONE
    while n:
        if n & 1:
            out = times(out, a, limit)
        n >>= 1
        if n:
            a = times(a, a, limit)
    return out


@dataclass(frozen=True)
class Vertex:
    atom: tuple
    # Nonnegative port numbers index neighbours in the present block.
    # -1 is a private vacancy, -2 the parent, -3-j the jth child.
    inside: tuple
    parent: str
    children: tuple
    frame: tuple
    axes: tuple


@dataclass(frozen=True)
class Record:
    roots: tuple
    sites: int
    atoms: int


def _centres(tree):
    """One vertex or the two ends of a canonical edge per component."""
    unseen = set(range(len(tree)))
    while unseen:
        queue = [unseen.pop()]
        for i in queue:
            for j in tree[i]:
                if j in unseen:
                    queue.append(j)
                    unseen.remove(j)
        left = set(queue)
        degree = {i: len(tree[i]) for i in queue}
        leaves = [i for i in queue if degree[i] == 1]
        while len(left) > 2:
            left.difference_update(leaves)
            next_layer = []
            for i in leaves:
                for j in tree[i]:
                    if j in left:
                        degree[j] -= 1
                        if degree[j] == 1:
                            next_layer.append(j)
            leaves = next_layer
        yield tuple(sorted(left))


class Blocks:
    """Intern rooted pieces shared within and across input molecules."""

    def __init__(self):
        self.index = {}
        self.pieces = []
        self.shapes = []
        self.labels = {}

    def add(self, piece):
        if piece not in self.index:
            self.index[piece] = len(self.pieces)
            self.pieces.append(piece)
            # A necessary unsigned colour. The actual map still checks all edges
            # and all frame ports. A coarse colour collision only adds work.
            colors = tuple(self.color(v) for v in piece)
            key = tuple(sorted(colors))
            self.shapes.append(self.labels.setdefault(key, len(self.labels)))
        return self.index[piece]

    def color(self, v):
        return (
            v.atom,
            v.frame[0],
            len(v.axes),
            tuple(sorted(e for _, e in v.inside)),
            v.parent,
            tuple(sorted((bond, self.shapes[i]) for bond, i in v.children)),
        )

    def read(self, smiles, stated=False):
        version, atoms, bonds, frames = json.loads(
            molecular_key(smiles, stated_tetrahedra=stated)
        )
        if version != "frame-1":
            raise ValueError("unsupported frame record")
        graph = igraph.Graph(n=len(atoms), edges=[(u, v) for _, u, v in bonds])
        adj = [{} for _ in atoms]
        tags = {}
        axes = defaultdict(dict)
        for kind, owner, slots in frames:
            if kind == "DB":
                a, b = slots[:2]
                axes[a][b] = slots[2:4]
                axes[b][a] = slots[4:6]
            else:
                tags[owner] = (kind, slots)
        for kind, a, b in bonds:
            if b in axes.get(a, {}):
                kind = "axis"
            adj[a][b] = kind
            adj[b][a] = "accept" if kind == "DATIVE" else kind
        # Do not split an assigned double bond. Its two sets of carriers
        # belong to a single relation, even on an acyclic arm.
        cuts = [i for i in graph.bridges() if adj[bonds[i][1]][bonds[i][2]] != "axis"]
        graph.delete_edges(cuts)
        pieces = graph.connected_components()
        owner = pieces.membership
        pieces = list(pieces)
        tree = [{} for _ in pieces]
        for i in cuts:
            _, a, b = bonds[i]
            tree[owner[a]][owner[b]] = (a, b)
            tree[owner[b]][owner[a]] = (b, a)

        def build(root, parent):
            todo = [(root, parent)]
            for i, prev in todo:
                todo.extend((j, i) for j in tree[i] if j != prev)
            ids = {}
            for i, prev in reversed(todo):
                ix = {a: j for j, a in enumerate(pieces[i])}
                row = []
                for a in pieces[i]:
                    ports = {-1: -1}
                    inside = []
                    up = ""
                    down = []
                    for b, bond in adj[a].items():
                        if owner[b] == i:
                            ports[b] = ix[b]
                            inside.append((ix[b], bond))
                        elif owner[b] == prev:
                            ports[b] = -2
                            up = bond
                        else:
                            down.append((bond, ids[owner[b]], b))
                    down.sort()
                    for j, (_, _, b) in enumerate(down):
                        ports[b] = -3 - j
                    kind, slots = tags.get(a, ("", ()))
                    frame = kind, tuple(ports[p] for p in slots)
                    ends = tuple(
                        sorted(
                            (ports[b], tuple(ports[p] for p in pair))
                            for b, pair in axes.get(a, {}).items()
                        )
                    )
                    row.append(
                        Vertex(
                            tuple(atoms[a]),
                            tuple(sorted(inside)),
                            up,
                            tuple((e, x) for e, x, _ in down),
                            frame,
                            ends,
                        )
                    )
                ids[i] = self.add(tuple(row))
            return ids[root]

        roots = []
        for centre in _centres(tree):
            if len(centre) == 1:
                roots.append((build(centre[0], None),))
            else:
                a, b = centre
                roots.append((build(a, b), build(b, a)))
        return Record(
            tuple(roots), sum(kind != "SP" for kind, _, _ in frames), len(atoms)
        )


@lru_cache(maxsize=4096)
def _readings(frame):
    return _relative_ports(*frame)


def assignments(left, right, colors):
    """Bijections of pendant edges preserving bond and rooted branch types."""
    groups = defaultdict(list)
    sources = defaultdict(list)
    for i, (e, x) in enumerate(left):
        sources[e, colors[x]].append(i)
    for j, (f, y) in enumerate(right):
        groups[f, colors[y]].append(j)
    if sources.keys() != groups.keys() or any(
        len(g) != len(groups[k]) for k, g in sources.items()
    ):
        return
    slots = [idx for sub in sources.values() for idx in sub]
    for choices in product(*(permutations(groups[k]) for k in sources)):
        yield dict(zip(slots, (x for perm in choices for x in perm), strict=True))


def _axis_components(piece):
    seen = set()
    for i in range(len(piece)):
        if i in seen:
            continue
        seen.add(i)
        comp = [i]
        for j in comp:
            for k, _ in piece[j].axes:
                if k not in seen:
                    seen.add(k)
                    comp.append(k)
        yield comp


class Kernel:
    def __init__(self, blocks, limit, budget):
        self.blocks = blocks
        self.limit = limit
        self.budget = budget
        self.maps = 0
        self.memo = {}
        self.local = {}
        self.site = {0: Total(1, (1, 1)), 1: Total(0, (1, -1))}

    def mul(self, a, b):
        return times(a, b, self.limit)

    def permanent(self, left, right, entry):
        """Sum all bijections, merging equal columns without losing multiplicity."""
        counts = Counter(right)
        targets = tuple(counts)
        states = {tuple(counts.values()): ONE}
        for x in left:
            next_states = {}
            for j, y in enumerate(targets):
                coeff = entry(x, y)
                if not coeff.coeff:
                    continue
                for remaining, value in states.items():
                    n = remaining[j]
                    if n:
                        key = remaining[:j] + (n - 1,) + remaining[j + 1 :]
                        total = self.mul(value, coeff)
                        if n > 1:
                            total = Total(
                                n * total.matches, tuple(n * c for c in total.coeff)
                            )
                        next_states[key] = plus(next_states.get(key, ZERO), total)
            states = next_states
            if not states:
                return ZERO
        return states.get((0,) * len(targets), ZERO)

    def vertex(self, u, v, inside, mirror):
        key = (u, v, inside, mirror)
        if key in self.local:
            return self.local[key]
        if not u.frame[0] and not u.axes and len(u.children) > 3:
            # The map of the parent ports carries no sign at this vertex.
            def entry(a, b):
                return self.block(a[1], b[1], mirror) if a[0] == b[0] else ZERO

            weight = self.permanent(u.children, v.children, entry)
            out = {(): weight} if weight.coeff else {}
            self.local[key] = out
            return out
        out = {}
        ports = {-1: -1, -2: -2}
        ports.update(inside)
        for match in assignments(u.children, v.children, self.blocks.shapes):
            term = ONE
            for i, j in match.items():
                ports[-3 - i] = -3 - j
                term = self.mul(
                    term, self.block(u.children[i][1], v.children[j][1], mirror)
                )
                if term == ZERO:
                    break
            if term == ZERO:
                continue
            kind, slots = u.frame
            if kind:
                sign = _readings(v.frame).get(tuple(ports[t] for t in slots))
                if sign is None:
                    continue
                if kind != "SP":
                    term = self.mul(term, self.site[sign ^ mirror])
            # Exchange of both carrier pairs preserves the relation.
            sides = dict(v.axes)
            signature = []
            for end, pair in u.axes:
                target = sides[ports[end]]
                image = tuple(ports[t] for t in pair)
                if image not in (target, target[::-1]):
                    raise ArithmeticError("incompatible double bond carriers")
                signature.append(int(image != target))
            s = tuple(signature)
            out[s] = plus(out.get(s, ZERO), term)
        self.local[key] = out
        return out

    def _placement(self, a, b, mapping, mirror, components):
        totals = []
        for i, u in enumerate(a):
            v = b[mapping[i]]
            edges = dict(v.inside)
            if any(edges.get(mapping[p]) != e for p, e in u.inside):
                return ZERO
            totals.append(
                self.vertex(u, v, tuple((p, mapping[p]) for p, _ in u.inside), mirror)
            )
            if not totals[-1]:
                return ZERO
        factors = Counter()
        for comp in components:
            if len(comp) == 1:
                factors[totals[comp[0]][()]] += 1
                continue
            weight = ZERO
            for choices in product(*(totals[i].items() for i in comp)):
                term = ONE
                ends = {}
                for i, (sig, sub) in zip(comp, choices, strict=True):
                    term = self.mul(term, sub)
                    for (j, _), d in zip(a[i].axes, sig, strict=True):
                        ends[i, j] = d
                for (i, j), s in ends.items():
                    if i < j:
                        term = self.mul(term, self.site[s ^ ends[j, i]])
                weight = plus(weight, term)
            factors[weight] += 1
        out = ONE
        for factor, multiplicity in factors.items():
            out = self.mul(out, power(factor, multiplicity, self.limit))
        return out

    def block(self, i, j, mirror):
        if self.blocks.shapes[i] != self.blocks.shapes[j]:
            return ZERO
        key = (i, j, mirror)
        if key in self.memo:
            return self.memo[key]

        # Child IDs precede their parents in the intern table. Evaluate
        # possible child pairs first, without one Python stack frame per
        # bridge or a recursive call back into the VF2 library.
        def children(piece):
            by_color = defaultdict(set)
            for v in self.blocks.pieces[piece]:
                color = self.blocks.color(v)
                for bond, child in v.children:
                    by_color[color, bond, self.blocks.shapes[child]].add(child)
            return by_color

        pending = [key]
        needed = set()
        while pending:
            task = pending.pop()
            if task in needed or task in self.memo:
                continue
            needed.add(task)
            left, right = children(task[0]), children(task[1])
            for label in left.keys() & right.keys():
                pending.extend(
                    (a, b, mirror) for a in left[label] for b in right[label]
                )
        for task in sorted(needed):
            self.memo[task] = self._contract(*task)
        return self.memo[key]

    def _contract(self, i, j, mirror):
        a, b = self.blocks.pieces[i], self.blocks.pieces[j]
        if len(a) == 1:
            out = self.vertex(a[0], b[0], (), mirror).get((), ZERO)
        else:
            components = list(_axis_components(a))
            palette = {}

            def graph(piece):
                g = igraph.Graph(
                    n=len(piece),
                    edges=[
                        (u, v)
                        for u, node in enumerate(piece)
                        for v, _ in node.inside
                        if u < v
                    ],
                )
                colors = [
                    palette.setdefault(self.blocks.color(v), len(palette))
                    for v in piece
                ]
                return g, colors

            g, ca = graph(a)
            h, cb = graph(b)
            out = ZERO
            failure = None

            def visit(_g, _h, forward, _back):
                nonlocal out, failure
                try:
                    self.maps += 1
                    if self.maps > self.budget:
                        return False
                    out = plus(out, self._placement(a, b, forward, mirror, components))
                    return True
                except BaseException as exc:  # noqa: BLE001 — re-raised after VF2
                    # The C callback cannot propagate a Python exception.
                    failure = exc
                    return False

            g.isomorphic_vf2(h, color1=ca, color2=cb, callback=visit)
            if failure is not None:
                raise failure
            if self.maps > self.budget:
                raise ValueError(
                    "block map budget exceeded, no partial result reported"
                )
        return out

    def component(self, x, y, mirror):
        if len(x) != len(y):
            return ZERO
        if len(x) == 1:
            return self.block(x[0], y[0], mirror)
        a, b = x
        c, d = y
        return plus(
            self.mul(self.block(a, c, mirror), self.block(b, d, mirror)),
            self.mul(self.block(a, d, mirror), self.block(b, c, mirror)),
        )

    def total(self, x, y, mirror):
        if (x.sites, x.atoms, len(x.roots)) != (y.sites, y.atoms, len(y.roots)):
            return ZERO
        return self.permanent(
            x.roots, y.roots, lambda a, b: self.component(a, b, mirror)
        )


def _integer(value):
    if value.bit_length() < 2000:
        return value
    return hex(value)


def _ratio(value, count):
    q = Fraction(value, count)
    if q.denominator == 1:
        return str(_integer(q.numerator))
    return f"{_integer(q.numerator)}/{_integer(q.denominator)}"


def compare(left, right=None, *, stated=False, budget=100000, max_degree=None):
    """Compare with an explicit second record or the spatial mirror by default."""
    if type(budget) is not int or budget <= 0:
        raise ValueError("expected a positive block map budget")
    if max_degree is not None and (type(max_degree) is not int or max_degree < 0):
        raise ValueError("expected a nonnegative maximum degree")
    graph = Blocks()
    x = graph.read(left, stated)
    y = x if right is None else graph.read(right, stated)
    mirror = right is None
    stop = x.sites if max_degree is None else min(x.sites, max_degree)
    limit = min(stop, 4)
    base = {
        "comparison": "mirror" if mirror else "pair",
        "sites": x.sites,
        "other_sites": y.sites,
    }
    used_maps = 0
    while True:
        evaluator = Kernel(graph, max(1, limit), budget)
        evaluator.maps = used_maps
        xy = evaluator.total(x, y, mirror)
        if not xy.coeff:
            return {**base, "common_unsigned_shape": False, "equivalent": False}
        xx = evaluator.total(x, x, False)
        yy = xx if mirror else evaluator.total(y, y, False)
        count = xy.coeff[0]
        if (
            not count
            or not xx.coeff
            or not yy.coeff
            or count != xx.coeff[0]
            or count != yy.coeff[0]
        ):
            raise ArithmeticError("unsigned isomorphism counts disagree")
        differences = [
            a + b - 2 * c for a, b, c in zip(xx.coeff, yy.coeff, xy.coeff, strict=True)
        ][: limit + 1]
        if len(differences) != limit + 1 or any(d < 0 for d in differences):
            raise ArithmeticError("invalid registration distance")
        first = next((k for k, d in enumerate(differences) if d), None)
        if (first is not None and xy.matches) or (
            first is None and not xy.matches and limit == x.sites
        ):
            raise ArithmeticError("moment and full registration tests disagree")
        if first is not None or xy.matches or limit == stop:
            return {
                **base,
                "common_unsigned_shape": True,
                "equivalent": bool(xy.matches),
                "unsigned_maps": _integer(count),
                "matching_maps": _integer(xy.matches),
                "block_maps": evaluator.maps,
                "through": limit,
                "first_difference": first,
                "order_decided": bool(xy.matches) or first is not None,
                "squared_distances": {
                    k: _ratio(d, count) for k, d in enumerate(differences) if k
                },
            }
        used_maps = evaluator.maps
        limit = min(stop, 2 * limit)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("left", type=Path, help="file with one SMILES")
    p.add_argument("right", nargs="?", type=Path, help="omit for mirror")
    p.add_argument("--stated-tetrahedra", action="store_true")
    p.add_argument("--max-block-maps", type=int, default=100000)
    p.add_argument("--max-degree", type=int)
    args = p.parse_args()
    try:
        out = compare(
            args.left.read_text().strip(),
            args.right.read_text().strip() if args.right else None,
            stated=args.stated_tetrahedra,
            budget=args.max_block_maps,
            max_degree=args.max_degree,
        )
        print(json.dumps(out, indent=2))
    except (ValueError, ArithmeticError, OSError, RuntimeError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
