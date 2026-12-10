"""Enumerate the low-excess skeletons and test strict constitutional reversals."""

from collections import Counter
from itertools import combinations, pairwise, product, zip_longest


def build(core, quaternary=(), extend=()):
    g = [set() for _ in range(1 + max(max(edge) for edge in core))]
    for i, j in core:
        g[i].add(j)
        g[j].add(i)
    b = len(g)

    def leaf(i):
        j = len(g)
        g.append({i})
        g[i].add(j)
        return j

    for i in range(b):
        first = None
        while len(g[i]) < 3 + (i in quaternary):
            j = leaf(i)
            if first is None:
                first = j
        if i in extend:
            leaf(first)
    return g


def path(n):
    return [(i - 1, i) for i in range(1, n)]


def cores(n):
    """All branch cores with n vertices and at most four ends, up to symmetry."""
    yield "path", path(n)

    def make(branch, arms, central=()):
        edges = list(central)
        n = max((max(edge) for edge in central), default=0) + 1
        for i, d in zip(branch, arms):
            seq = [i] + list(range(n, n + d))
            edges.extend(pairwise(seq))
            n += d
        return edges

    for a in range(1, n):
        for b in range(a, n):
            c = n - 1 - a - b
            if c >= b:
                yield "Y", make((0, 0, 0), (a, b, c))
            for c in range(b, n):
                d = n - 1 - a - b - c
                if d >= c:
                    yield "star", make((0,) * 4, (a, b, c, d))
    for a, b, c, d in product(range(1, n), repeat=4):
        dist = n - 1 - a - b - c - d
        if dist > 0 and a <= b and c <= d and (a, b) <= (c, d):
            yield "H", make((0, 0, dist, dist), (a, b, c, d), path(dist + 1))


def subdivide(g, remaining):
    if remaining == 0:
        yield g
        return
    for i, ns in enumerate(g):
        for j in ns:
            if i >= j:
                continue
            h = [s.copy() for s in g] + [{i, j}]
            h[i].remove(j)
            h[j].remove(i)
            h[i].add(len(g))
            h[j].add(len(g))
            yield from subdivide(h, remaining - 1)


def base(k, excess):
    """Generate trees with n=2k+2+excess, including a forced subdivision at each active end."""
    if k < 2 or excess not in (2, 3, 4):
        raise ValueError("requires k >= 2 and excess in {2, 3, 4}")
    for u in range(excess // 2 + 1):
        v = k + u
        for name, core in cores(v):
            deg = Counter(i for edge in core for i in edge)
            ends = [i for i in range(v) if deg[i] == 1]
            for q in range(excess - 2 * u + 1):
                d = excess - 2 * u - q
                if len(ends) > u + d:
                    continue
                for qs in combinations(range(v), q):
                    if any(deg[i] == 4 and i not in qs for i in range(v)):
                        continue
                    for exempt in combinations(ends, min(u, len(ends))):
                        ext = set(ends) - set(exempt)
                        yield from (
                            (name, h)
                            for h in subdivide(build(core, qs, ext), d - len(ext))
                        )


def shape(g):
    def key(i, p):
        return "(" + "".join(sorted(key(j, i) for j in g[i] if j != p)) + ")"

    return min(key(i, -1) for i in range(len(g)))


def rank(g, i):
    """Constitutional carbon-neighbour order, or empty upon any tie. H ranks last."""

    # A ring duplicate terminates with three zero-valued phantom atoms.
    # Each path has its own visited mask, including for a focus outside the ring.
    def key(v, seen, prev):
        if seen & (1 << v):
            return ((6,), (0, 0, 0))
        children = sorted(
            [key(j, seen | (1 << v), v) for j in g[v] if j != prev]
            + [((1,),)] * (4 - len(g[v])),
            reverse=True,
        )
        return ((6,),) + tuple(
            sum(row, ()) for row in zip_longest(*children, fillvalue=())
        )

    keys = {v: key(v, 1 << i, i) for v in g[i]}
    if len(set(keys.values())) < len(keys):
        return ()
    return tuple(sorted(keys, key=keys.get))


def census(k, excess):
    seen = set()
    stats = Counter()
    types = Counter()
    winners = []
    for typ, g in base(k, excess):
        form = shape(g)
        if form in seen:
            continue
        seen.add(form)
        old = {i: rank(g, i) for i in range(len(g)) if len(g[i]) >= 3}
        old = {i: o for i, o in old.items() if o}
        if len(old) != k:
            continue
        assert len(g) == 2 * k + 2 + excess
        stats["trees"] += 1
        types[typ] += 1
        for a, b in combinations(
            [i for i in range(len(g)) if i not in old and len(g[i]) < 4], 2
        ):
            if b in g[a]:
                continue
            stats["bonds"] += 1
            g[a].add(b)
            g[b].add(a)
            for i, o in old.items():
                n = rank(g, i)
                if (
                    not n
                    or sum(n.index(x) > n.index(y) for x, y in combinations(o, 2)) % 2
                    == 0
                ):
                    break
            else:
                edges = tuple(
                    (i, j)
                    for i, ns in enumerate(g)
                    for j in sorted(ns)
                    if i < j and (i, j) != (a, b)
                )
                winners.append((typ, a, b, edges))
            g[a].remove(b)
            g[b].remove(a)
    return stats, types, winners


# Each triple counts unlabelled open trees, eligible indexed bonds, and successes.
EXPECTED = {
    2: {2: (1, 13, 1), 4: (1, 26, 0)},
    3: dict(
        enumerate(
            [
                (3, 55, 4),
                (3, 76, 0),
                (5, 167, 0),
                (5, 212, 0),
                (7, 367, 0),
                (8, 507, 0),
                (10, 754, 0),
                (11, 972, 0),
                (14, 1433, 0),
                (15, 1760, 0),
                (18, 2400, 0),
                (20, 3006, 0),
                (23, 3871, 0),
            ],
            2,
        )
    ),
    4: {
        3: (14, 449, 1),
        5: (37, 1902, 0),
        7: (81, 6037, 0),
        9: (154, 15642, 0),
        11: (269, 35663, 0),
        13: (439, 73561, 0),
    },
}


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-k", type=int, default=9, choices=range(2, 15))
    args = parser.parse_args()
    for excess, rows in EXPECTED.items():
        for k, expected in rows.items():
            if k > args.max_k:
                continue
            stats, types, winners = census(k, excess)
            observed = (stats["trees"], stats["bonds"], len(winners))
            if observed != expected:
                raise AssertionError((k, excess, observed, expected))
            print(
                f"k={k} n={2 * k + 2 + excess} trees,bonds,wins={observed} core counts={dict(types)}",
                flush=True,
            )
            if k == 3 and excess == 4:
                print("C12 witness (core, closure endpoints, open edges):", winners[0])


if __name__ == "__main__":
    main()
