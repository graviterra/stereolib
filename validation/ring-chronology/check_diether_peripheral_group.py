"""Obstruct spatial symmetries of two saturated, element-labelled diether graphs.

Exact Wirtinger diagrams of the heavy graph, elementary Tietze eliminations
and Whitehead peak reduction of a tuple of six meridian conjugacy classes.
"""

import gzip
from fractions import Fraction
from functools import cmp_to_key
from itertools import combinations, pairwise, permutations, product

from alkene_link_mirror_path import cross, dot, sub
from check_diether_end_exchange import grid
from check_diether_stereo_orbits import HUBS, PACKET, constitutional, edges
from rdkit import Chem


def arcs(m):
    """Orient the six topological edges; degree-two vertices stay in the geometry."""
    adj = [{a.GetIdx() for a in v.GetNeighbors()} for v in m.GetAtoms()]
    l, u, v, r = HUBS
    for a, b in ((l, u), (v, r)):
        adj[a].remove(b)
        adj[b].remove(a)

    def walk(a, b, target):
        path = [a, b]
        while path[-1] != target:
            assert len(path) <= len(adj)
            (nxt,) = adj[path[-1]] - {path[-2]}
            path.append(nxt)
        return tuple(path)

    left, right = (walk(a, min(adj[a]), a) for a in (l, r))
    short, long = sorted((walk(u, j, v) for j in adj[u]), key=len)
    p = (left, (l, u), short, long, (v, r), right)
    assert len(short) == 11 and len(long) == 15
    assert {tuple(sorted(e)) for row in p for e in pairwise(row)} == edges(m)
    return p


def det(a, b):
    return a[0] * b[1] - a[1] * b[0]


def angular_cmp(a, b):
    def half(v):
        return int(v[1] < 0 or (v[1] == 0 and v[0] < 0))

    x, y = a[0], b[0]
    if half(x) != half(y):
        return half(x) - half(y)
    z = det(x, y)
    assert z
    return -1 if z > 0 else 1


def diagram(x, p, normal):
    """Return Wirtinger relators and the start-arc meridian on each topological edge."""
    h = cross(normal, (0, 1, 0))
    k = cross(normal, h)
    assert any(h) and dot(cross(h, k), normal) > 0
    pts = [(dot(v, h), dot(v, k), dot(v, normal)) for v in x]
    assert len({v[:2] for v in pts}) == len(pts)
    es = [(a, b, i) for i, path in enumerate(p) for a, b in pairwise(path)]
    hits = [[] for e in es]
    sites = set()
    for i, j in combinations(range(len(es)), 2):
        a, b, _ = es[i]
        c, d, _ = es[j]
        u = sub(pts[b], pts[a])
        v = sub(pts[d], pts[c])
        w = sub(pts[c], pts[a])
        den = det(u, v)
        # Reject parallel directions, endpoint contacts, and triple points in these chosen views.
        assert den
        if {a, b} & {c, d}:
            continue
        t = Fraction(det(w, v), den)
        s = Fraction(det(w, u), den)
        if not (0 <= t <= 1 and 0 <= s <= 1):
            continue
        assert 0 < t < 1 and 0 < s < 1
        pt = tuple(pts[a][q] + t * u[q] for q in (0, 1))
        assert pt not in sites
        sites.add(pt)
        depth = pts[a][2] + t * u[2] - pts[c][2] - s * v[2]
        assert depth
        sg = 1 if den * depth > 0 else -1
        hits[i].append((t, pt, depth > 0, sg))
        hits[j].append((s, pt, depth < 0, sg))
    visits = [[] for path in p]
    for (_, _, i), ev in zip(es, hits, strict=True):
        visits[i].extend(sorted(ev))
    crossings = {}
    hubs = {}
    starts = []
    n = 0

    def arm(a, b, sign, gen):
        hubs.setdefault(a, []).append((sub(pts[b], pts[a]), sign * gen))

    for row, ev in zip(p, visits, strict=True):
        n += 1
        g = n
        starts.append(g)
        arm(row[0], row[1], 1, g)
        for _, pt, over, sg in ev:
            rel = crossings.setdefault(pt, {})
            if over:
                rel["o"] = g
            else:
                n += 1
                rel.update(u=g, v=n, s=sg)
                g = n
        arm(row[-1], row[-2], -1, g)
    rels = []
    for c in crossings.values():
        o, u, v, s = (c[key] for key in ("o", "u", "v", "s"))
        rels.append((-s * o, u, s * o, -v))
    assert len(hubs) == 4 and all(len(q) == 3 for q in hubs.values())
    for cw in hubs.values():
        rels.append(tuple(v for _, v in sorted(cw, key=cmp_to_key(angular_cmp))))
    return n, rels, starts


def inverse(w):
    return tuple(-v for v in reversed(w))


def reduce_word(w):
    result = []
    for v in w:
        if result and result[-1] == -v:
            result.pop()
        else:
            result.append(v)
    return tuple(result)


def substitute(w, images):
    return reduce_word(
        k for v in w for k in (images[abs(v)] if v > 0 else inverse(images[-v]))
    )


def free_meridians(n, rels, starts):
    """Eliminate one uniquely occurring unknown at a time. All residual relators must vanish."""
    for basis in combinations(range(1, n + 1), 3):
        w = {v: (i,) for i, v in enumerate(basis, 1)}
        changed = True
        while changed:
            changed = False
            for rel in rels:
                unknown = [i for i, v in enumerate(rel) if abs(v) not in w]
                if len(unknown) != 1:
                    continue
                (i,) = unknown
                rest = substitute(rel[i + 1 :] + rel[:i], w)
                w[abs(rel[i])] = inverse(rest) if rel[i] > 0 else rest
                changed = True
        if len(w) == n and all(not substitute(r, w) for r in rels):
            return tuple(w[i] for i in starts)
    raise ValueError("No free basis certified in this view")


def cyclic(w):
    w = reduce_word(w)
    while len(w) > 1 and w[0] == -w[-1]:
        w = w[1:-1]
    return min((w[i:] + w[:i] for i in range(len(w))), default=())


def transform(t, aut):
    return tuple(cyclic(substitute(w, aut)) for w in t)


def moves():
    xs = (1, 2, 3)
    signed = [
        dict(zip(xs, ((a * s,) for a, s in zip(p, sg, strict=True)), strict=True))
        for p in permutations(xs)
        for sg in product((-1, 1), repeat=3)
    ]
    second = []
    letters = {1, -1, 2, -2, 3, -3}
    for a in sorted(letters):
        other = sorted(letters - {a, -a})
        for size in range(5):
            for add in combinations(other, size):
                subset = {a, *add}
                aut = {
                    x: (x,)
                    if abs(a) == x
                    else ((-a,) if -x in subset else ())
                    + (x,)
                    + ((a,) if x in subset else ())
                    for x in xs
                }
                if aut not in second:
                    second.append(aut)
    assert len(signed) == 48 and len(second) == 91
    return signed, second


TYPE_I, TYPE_II = moves()


def canonical(t):
    return min(transform(t, a) for a in TYPE_I)


def size(t):
    return sum(map(len, t))


def minimum(t):
    t = tuple(map(cyclic, t))
    while True:
        q = [(size(x), x) for a in TYPE_II if size(x := transform(t, a)) < size(t)]
        if not q:
            return canonical(t)
        t = min(q)[1]


def plateau(t):
    """Enumerate all minimal tuples modulo signed generator permutations."""
    t = minimum(t)
    seen = {t}
    queue = [t]
    while queue:
        current = queue.pop()
        for a in TYPE_II:
            v = transform(current, a)
            assert size(v) >= size(t)
            if size(v) == size(t):
                nxt = canonical(v)
                if nxt not in seen:
                    seen.add(nxt)
                    queue.append(nxt)
    return frozenset(seen)


def certificate(m, normal):
    m = constitutional(m)
    p = arcs(m)
    coords = grid(m, range(m.GetNumAtoms()))
    matches = m.GetSubstructMatches(m, uniquify=False, useChirality=False)
    assert len(matches) == 2 and tuple(range(72)) in matches
    (exchange,) = (
        perm for perm in matches if tuple(perm[i] for i in HUBS) == HUBS[::-1]
    )
    images = []
    for e in p:
        u = tuple(exchange[i] for i in e)
        (image,) = ((i, s) for i, v in enumerate(p) for s in (1, -1) if u == v[::s])
        images.append(image)
    n, rels, starts = diagram(coords, p, normal)
    words = free_meridians(n, rels, starts)
    targets = tuple(words[i] if s == 1 else inverse(words[i]) for i, s in images)
    orbit = plateau(words)
    test = tuple(
        minimum(t) in orbit
        for t in (targets, tuple(map(inverse, words)), tuple(map(inverse, targets)))
    )
    assert all(size(t) == 30 for t in orbit) and len(orbit) == 2
    return test, len(rels) - 4


def main():
    views = {"negative": ((1, 1, 3), (-2, 1, 3)), "positive": ((-1, 1, 2), (0, -2, 1))}
    checks = {"negative": (True, False, False), "positive": (False, False, True)}
    seen = set()
    with gzip.open(PACKET, "rb") as f:
        for m in Chem.ForwardSDMolSupplier(f, removeHs=False):
            tag = m.GetProp("ParentState")
            if tag not in views or m.GetProp("OrderedCIP") != "RRRR":
                continue
            assert tag not in seen
            seen.add(tag)
            for normal in views[tag]:
                flags, c = certificate(m, normal)
                assert flags == checks[tag]
                print(
                    f"{tag} {normal}, {c} crossings: exchange, mirror identity, mirror exchange allowed by group = {flags}"
                )
    assert seen == set(views)
    print(
        "Positive branch forbids proper end exchange. Negative branch forbids either action under reflection."
    )


if __name__ == "__main__":
    main()
