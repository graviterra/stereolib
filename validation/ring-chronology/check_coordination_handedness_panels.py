"""Exact signed-volume panels for six registered, center-relative ligand vectors."""

from collections import Counter
from itertools import combinations, permutations

SITES = tuple(range(6))
TRIPLES = tuple(combinations(SITES, 3))
AXES = ((1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1))
OCT_PANEL = ("123", "124", "135", "145")
SPAN_PANEL = ("123", "124", "135", "146", "236", "256", "345", "456")


def det(a: tuple, b: tuple, c: tuple) -> int:
    return sum(a[i] * (b[(i+1) % 3] * c[(i+2) % 3] -
                       b[(i+2) % 3] * c[(i+1) % 3]) for i in range(3))


def gram(points: tuple) -> tuple:
    return tuple(tuple(sum(x*y for x, y in zip(a, b)) for b in points) for a in points)


def signs(points: tuple) -> tuple:
    volumes = (det(*(points[i] for i in triple)) for triple in TRIPLES)
    return tuple((d > 0) - (d < 0) for d in volumes)


def reflect(points: tuple) -> tuple:
    return tuple((-x, y, z) for x, y, z in points)


def panel_indices(words: tuple) -> tuple:
    return tuple(TRIPLES.index(tuple(int(c) - 1 for c in word)) for word in words)


def panel_counts(supports: list, sizes: tuple, witness: tuple) -> list:
    """Count unordered panels with full coverage. Ordering each triple only flips its sign."""
    masks = [sum(1 << i for i, row in enumerate(supports) if row[t])
             for t in range(len(TRIPLES))]
    full = (1 << len(supports)) - 1

    def covers(panel: tuple) -> bool:
        covered = 0
        for t in panel:
            covered |= masks[t]
        return covered == full

    assert covers(panel_indices(witness))
    return [sum(covers(p) for p in combinations(range(len(TRIPLES)), k)) for k in sizes]


def octahedron() -> None:
    profiles = {}
    for points in permutations(AXES):
        g = gram(points)
        row = signs(points)
        profiles.setdefault(g, Counter())[row] += 1
        for triple, sign in zip(TRIPLES, row):
            assert bool(sign) == all(g[i][j] == 0 for i, j in combinations(triple, 2))
    assert len(profiles) == 15
    supports = []
    for orientations in profiles.values():
        a, b = orientations
        assert orientations[a] == orientations[b] == 24
        assert a == tuple(-x for x in b)
        assert sum(map(abs, a)) == 8
        supports.append(a)
    counts = panel_counts(supports, (0, 1, 2, 3, 4), OCT_PANEL)
    assert counts == [0, 0, 0, 0, 240]
    sets = [{i for i, s in enumerate(supports) if s[t]} for t in range(20)]
    assert all(len(s) == 6 for s in sets)
    assert Counter(len(a & b) for a, b in combinations(sets, 2)) == {2: 180, 6: 10}
    print("Ideal octahedron: 720 registrations; 15 Gram profiles x 2 hands x 24 rotations.")
    print("Fully covering panels at sizes 0..4:", counts, "witness", *OCT_PANEL)
    print("Lower bound: first triple covers 6, each additional triple adds at most 4.")
    print("Adaptive after Gram: any transversal of the three trans pairs; exactly one sign.")


def partitions(n: int, prefix: tuple = ()) -> list:
    if len(prefix) == n:
        return [prefix]
    return [row for c in range(max(prefix, default=-1) + 2)
            for row in partitions(n, prefix + (c,))]


def repeated_labels(patterns: list) -> None:
    """Identify colorings whose mirror can be superposed by a proper rotation."""
    g = gram(AXES)
    by_hand = {1: [], -1: []}
    for p in permutations(SITES):
        points = tuple(AXES[i] for i in p)
        if gram(points) == g:
            by_hand[det(points[0], points[2], points[4])].append(p)
    assert len(by_hand[1]) == len(by_hand[-1]) == 24
    reflection = (1, 0, 2, 3, 4, 5)
    achiral = set()
    for labels in patterns:
        reflected = tuple(labels[i] for i in reflection)
        direct = any(tuple(reflected[i] for i in p) == labels for p in by_hand[1])
        improper = any(tuple(labels[i] for i in p) == labels for p in by_hand[-1])
        assert direct == improper
        if improper:
            achiral.add(labels)
    assert len(achiral) == 150
    assert (0, 0, 1, 2, 3, 4) in achiral  # exchanging an antipodal equal pair
    assert (0, 1, 0, 2, 3, 4) not in achiral  # one adjacent equal pair
    print(f"Unregistered identical colors: {len(achiral)}/{len(patterns)} equality patterns "
          "admit an improper symmetry; an antipodal equal pair suffices, an adjacent one need not.")


def full_span(patterns: list) -> None:
    """Rainbow coverage characterizes all rank-three configurations of nonzero vectors."""
    supports = []
    for colors in patterns:
        if max(colors) != 2:
            continue
        points = tuple(tuple((i+1)*x for x in AXES[2*c]) for i, c in enumerate(colors))
        row = signs(points)
        assert gram(points) == gram(reflect(points))
        assert signs(reflect(points)) == tuple(-s for s in row)
        assert all(bool(s) == (len({colors[i] for i in t}) == 3)
                   for t, s in zip(TRIPLES, row))
        supports.append(row)
    assert len(supports) == 90
    counts = panel_counts(supports, (6, 7, 8), SPAN_PANEL)
    assert counts == [0, 0, 120]
    # A line inside a plane spanned by two independent vectors gives three
    # nonempty layers: on the line, in the plane off the line, and off the plane.
    # Any triple meeting all three layers is independent.
    panel = panel_indices(SPAN_PANEL)
    points = ((1, 1, 1), (2, 3, 4), (3, 1, 2), (2, 2, 2), (3, 4, 5), (4, 2, 3))
    g = gram(points)
    row = signs(points)
    for t, sign in zip(TRIPLES, row):
        principal = tuple(tuple(g[i][j] for j in t) for i in t)
        assert det(*principal) == det(*(points[i] for i in t))**2
        assert (det(*principal) > 0) == bool(sign)
    assert any(row[t] for t in panel)
    planar = tuple((x, y, 0) for x, y, _ in points)
    assert not any(signs(planar))
    assert reflect(planar) == tuple((-x, y, -z) for x, y, z in planar)  # proper half-turn
    # If zero vectors were permitted, a profile with just three nonzero
    # independent vectors makes their specific triple the only useful query.
    for t in TRIPLES:
        points = tuple(AXES[2*t.index(i)] if i in t else (0, 0, 0) for i in SITES)
        assert sum(map(abs, signs(points))) == 1 and signs(points)[TRIPLES.index(t)]
    print("Six nonzero full-span vectors: all 90 three-class partitions; counts at sizes "
          f"6,7,8 = {counts}; witness", *SPAN_PANEL)
    print("Lower bound: each site's link must connect the other five, so 3q >= 6*4. "
          "One Gram-selected positive principal 3-minor suffices adaptively.")
    print("Controls: exact general Gram minor = squared oriented volume; "
          "rank two has no hand; allowing zero vectors forces all 20 fixed triples.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to retain the verification assertions.")
    patterns = partitions(6)
    assert len(patterns) == 203
    octahedron()
    repeated_labels(patterns)
    full_span(patterns)
