"""Replay exact identifiability of arbitrary populations on binary stereo supports.

Requires only Python 3.10+. The marginal matrix is built from cell indicators.
Its rational row rank is checked against dual-code distances and, independently
for cuts, minimum T-join sizes from shortest paths and perfect matchings.
"""

from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def marginal_ranks(support, m):
    """Cumulative exact rank of ordinary marginal cells, including normalization."""
    pivots = {}
    ranks = []
    for order in range(m + 1):
        for indices in combinations(range(m), order):
            mask = sum(1 << i for i in indices)
            projected = [word & mask for word in support]
            for cell in set(projected):
                row = [int(value == cell) for value in projected]
                for col in range(len(row)):
                    if not row[col]:
                        continue
                    if col not in pivots:
                        pivots[col] = row
                        break
                    pivot = pivots[col]
                    a, b = row[col], pivot[col]
                    factor = gcd(a, b)
                    row = [(b // factor) * x - (a // factor) * y
                           for x, y in zip(row, pivot)]
        ranks.append(len(pivots))
        if ranks[-1] == len(support):
            ranks.extend([len(support)] * (m - order))
            break
    return ranks


def subspaces(m):
    spaces = {frozenset([0])}
    for element in range(1, 1 << m):
        spaces.update([space | {a ^ element for a in space}
                       for space in spaces if element not in space])
    return spaces


def cumulative(histogram, m):
    count = 0
    ranks = []
    for order in range(m + 1):
        count += histogram[order]
        ranks.append(count)
    return ranks


def check_binary_supports():
    count = 0
    for m in range(5):
        for support in subspaces(m):
            ambient = set(range(1 << m))
            dual = [a for a in ambient if all((a & w).bit_count() % 2 == 0 for w in support)]
            histogram = Counter()
            while ambient:
                representative = next(iter(ambient))
                coset = [representative ^ d for d in dual]
                histogram[min(a.bit_count() for a in coset)] += 1
                ambient.difference_update(coset)
            assert marginal_ranks(sorted(support), m) == cumulative(histogram, m)
            count += 1
    assert count == 91
    print(f"{count} binary linear supports through four positions: marginal ranks equal dual-coset counts")


def cuts(n, edges):
    return sorted({
        sum(1 << i for i, (a, b) in enumerate(edges) if ((sides >> a) ^ (sides >> b)) & 1)
        for sides in range(1 << n)
    })


def t_join_histogram(n, edges):
    """One entry per even boundary. Return None for disconnected graphs."""
    adj = [[] for _ in range(n)]
    for a, b in edges:
        adj[a].append(b)
        adj[b].append(a)
    distances = []
    for start in range(n):
        row = {start: 0}
        queue = deque([start])
        while queue:
            a = queue.popleft()
            for b in adj[a]:
                if b not in row:
                    row[b] = row[a] + 1
                    queue.append(b)
        if len(row) != n:
            return None
        distances.append(row)

    @lru_cache(None)
    def matching_cost(vertices):
        if not vertices:
            return 0
        a, *rest = vertices
        return min(distances[a][b] + matching_cost(tuple(x for x in rest if x != b))
                   for b in rest)

    return Counter(matching_cost(vertices) for k in range(0, n + 1, 2)
                   for vertices in combinations(range(n), k))


def check_connected_graphs():
    count = 0
    for n in range(1, 5):
        pairs = list(combinations(range(n), 2))
        for flags in product((0, 1), repeat=len(pairs)):
            edges = [e for e, flag in zip(pairs, flags) if flag]
            h = t_join_histogram(n, edges)
            if h is None:
                continue
            assert marginal_ranks(cuts(n, edges), len(edges)) == cumulative(h, len(edges))
            count += 1
    assert count == 44
    print(f"All {count} connected labelled graphs through four vertices: marginal ranks equal T-join counts")


def cycle_ranks_and_populations():
    for n in range(3, 11):
        edges = [(i, (i + 1) % n) for i in range(n)]
        support = cuts(n, edges)
        assert support == [x for x in range(1 << n) if x.bit_count() % 2 == 0]
        threshold = n // 2
        histogram = t_join_histogram(n, edges)
        assert max(histogram) == threshold
        if n <= 6:
            ranks = marginal_ranks(support, n)
            assert ranks == cumulative(histogram, n)
            if n == 4:
                assert ranks[:3] == [1, 5, 8]
            if n == 5:
                assert ranks[:3] == [1, 6, 16]
        # Sum the character over all consecutive windows of this size. This
        # gives two populations invariant under rotations and reflections.
        windows = [sum(1 << ((start + i) % n) for i in range(threshold))
                   for start in range(n)]
        score = [sum((-1) ** ((s & x).bit_count() % 2) for s in windows) for x in support]
        weights = [[2 * n + sign * c for c in score] for sign in (-1, 1)]
        assert all(sum(row) == 2 * n * len(support) and min(row) > 0 for row in weights)
        for order in range(threshold):
            for observed in combinations(range(n), order):
                mask = sum(1 << i for i in observed)
                delta = Counter()
                for x, a, b in zip(support, *weights):
                    delta[x & mask] += a - b
                assert not any(delta.values()), (n, observed)
        cell = [sum(p for x, p in zip(support, row) if x & windows[0] == 0) for row in weights]
        assert cell[0] != cell[1], n
    print("Cycles 3 through 10: thresholds floor(n/2); positive dihedrally invariant populations separate at threshold")


def triene_fractions(a, b, c):
    """Recover ordered weights of ZZZ, ZEE, EZE, EEZ from E fractions."""
    return (1 - (a + b + c) / 2, (-a + b + c) / 2,
            (a - b + c) / 2, (a + b - c) / 2)


def e_fractions(weights):
    _, zee, eze, eez = weights
    return (eze + eez, zee + eez, zee + eze)


def check_triene():
    weights = tuple(Fraction(i, 10) for i in (1, 2, 3, 4))
    observed = tuple(Fraction(i, 10) for i in (7, 6, 5))
    assert e_fractions(weights) == observed and triene_fractions(*observed) == weights
    grid = [Fraction(i, 6) for i in range(7)]
    for a, b, c in product(grid, repeat=3):
        weights = triene_fractions(a, b, c)
        assert sum(weights) == 1 and e_fractions(weights) == (a, b, c)
        admissible = a + b + c <= 2 and a <= b + c and b <= a + c and c <= a + b
        assert (min(weights) >= 0) == admissible
    # No inequality is redundant. Each displayed observation violates just one.
    for i, triple in enumerate(((1, 1, 1), (1, 0, 0), (0, 1, 0), (0, 0, 1))):
        recovered = triene_fractions(*map(Fraction, triple))
        assert [j for j, value in enumerate(recovered) if value < 0] == [i]
    print("Triene rational reconstruction (7,6,5)/10 -> (1,2,3,4)/10; four population inequalities checked")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    check_binary_supports()
    check_connected_graphs()
    cycle_ranks_and_populations()
    check_triene()
