"""Independent moment checks for count profiles and the last-draw bound."""

import sys
from collections import Counter
from itertools import combinations, permutations
from math import factorial, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_profile import extremal


def permute(row, g):
    return tuple(row[j] for j in g)


def closure(d, generators):
    identity = tuple(range(d))
    seen, stack = {identity}, [identity]
    while stack:
        g = stack.pop()
        for h in generators:
            gh = permute(g, h)
            if gh not in seen:
                seen.add(gh)
                stack.append(gh)
    return frozenset(seen)


def subgroups_four():
    """Every subgroup can be reached by adjoining one permutation at a time."""
    full = set(permutations(range(4)))
    seen = {closure(4, [])}
    stack = list(seen)
    while stack:
        group = stack.pop()
        for g in full - group:
            larger = closure(4, [*group, g])
            if larger not in seen:
                seen.add(larger)
                stack.append(larger)
    assert len(seen) == 30
    return seen


def partitions(total, cap):
    if total == 0:
        yield ()
    for n in range(min(cap, total), 0, -1):
        for rest in partitions(total - n, n):
            yield (n, *rest)


def bounds(row):
    # Evaluate the pair-minimum formula and the row product, independently
    # of the column construction in extremal().
    sizes = sorted(Counter(row).values(), reverse=True)
    order = sum(min(a, b) for a, b in combinations(sizes, 2))
    group_size = prod(i**n for i, n in enumerate(sizes, 1)) // 2
    return order, group_size


def check_construction(row):
    result = extremal(row)
    order, size = bounds(row)
    assert result["first_difference"] == order
    assert result["minimum_group_order"] == size
    action = result["action"]
    d = len(row)
    assert action["degree"] == d and tuple(action["left"]) == row
    assert sorted(action["right"]) == sorted(row)
    assert all(sorted(g) == list(range(d)) for g in action["generators"])
    group = closure(d, action["generators"])
    assert len(group) == size
    cols = result["columns"]
    assert sorted(i for col in cols for i in col) == list(range(d))
    assert all(len({row[i] for i in col}) == len(col) for col in cols)
    assert all({g[i] for i in col} == set(col) for col in cols for g in group)

    # Group-size times the squared tensor distance, with integer weights.
    # Only the overlap histogram is needed, even at order fifteen.
    left, right = row, tuple(action["right"])
    overlap = Counter()
    for g in group:
        for a, b, sign in ((left, left, 1), (right, right, 1), (left, right, -2)):
            overlap[sum(a[i] * b[j] for i, j in enumerate(g))] += sign
    for k in range(1, order + 1):
        gap = sum(n * dot**k for dot, n in overlap.items())
        if k < order:
            assert gap == 0
        else:
            assert gap > 0
    return group, right


def compositions(n, d):
    if d == 1:
        yield (n,)
    else:
        for first in range(n + 1):
            for rest in compositions(n - first, d - 1):
                yield (first, *rest)


def draw_laws(rows):
    """Histogram weights of iid draws via one-draw transitions, before averaging."""
    d, n = len(rows[0]), sum(rows[0])
    indices = [list(compositions(k, d)) for k in range(1, n + 1)]
    laws = {}
    for row in rows:
        current = {(0,) * d: 1}
        levels = []
        for k, histograms in enumerate(indices, 1):
            following = Counter()
            for hist, weight in current.items():
                for j, count in enumerate(row):
                    if count:
                        dest = hist[:j] + (hist[j] + 1,) + hist[j + 1 :]
                        following[dest] += weight * count
            assert sum(following.values()) == n**k
            levels.append(tuple(following[h] for h in histograms))
            current = following
        laws[row] = levels
    return laws


def average(laws, row, group):
    # Average after all draws. Retain the group-size factor for exact arithmetic.
    images = [laws[permute(row, g)] for g in group]
    return tuple(tuple(map(sum, zip(*level))) for level in zip(*images))


def check_pair(group, left, right, a, b):
    n = sum(left)
    first = next((k for k, (x, y) in enumerate(zip(a, b), 1) if x != y), None)
    assert first is not None and first <= n
    if sorted(left) == sorted(right):
        bound, minimum = bounds(left)
        assert first <= bound
        if first == bound:
            assert len(group) >= minimum
    if first == n:
        # The full histogram identifies the population on an all-distinct
        # draw. Each matching map contributes N! permutations of individuals.
        hits = Counter(permute(left, g) for g in group)
        hits.subtract(permute(right, g) for g in group)
        gaps = tuple(x - y for x, y in zip(a[-1], b[-1], strict=True))
        assert gaps == tuple(factorial(n) * hits[h] for h in compositions(n, len(left)))
        # All sequences with a given histogram have the same probability.
        # Combining them preserves total variation.
        assert sum(map(abs, gaps)) == 2 * len(group) * factorial(n)
    return first


def main():
    for invalid in ([], [0], [1, 1], [0, -1, 3], [0, True], [0, 1.5]):
        try:
            extremal(invalid)
        except ValueError:
            continue
        raise AssertionError(invalid)

    examples = 0
    for d in range(2, 7):
        for sizes in partitions(d, d):
            if len(sizes) < 2:
                continue
            for gapped in (False, True):
                counts = [
                    ((i + 1) ** 2 if gapped else i)
                    for i, n in enumerate(sizes)
                    for _ in range(n)
                ]
                row = tuple(counts[::2] + counts[1::2][::-1])
                check_construction(row)
                examples += 1

    groups = subgroups_four()
    pairs = different_profiles = last = 0
    for n in range(1, 7):
        laws = draw_laws(list(compositions(n, 4)))
        for group in groups:
            # One representative per orbit, including populations of different profiles.
            models = [
                (r, average(laws, r, group))
                for r in laws
                if r == min(permute(r, g) for g in group)
            ]
            for (r, a), (s, b) in combinations(models, 2):
                first = check_pair(group, r, s, a, b)
                pairs += 1
                different_profiles += sorted(r) != sorted(s)
                last += first == n

    # Explicit saturation at every N, including a transitive and a two-orbit action.
    shapes = ((1, 1), (2, 2), (1, 1, 1), (2, 2, 1), (3, 3, 1), (1, 1, 1, 1))
    for n, sizes in enumerate(shapes, 1):
        row = tuple(i for i, count in enumerate(sizes) for _ in range(count))
        group, other = check_construction(row)
        orbits = {frozenset(g[i] for g in group) for i in range(len(row))}
        assert len(orbits) == (sizes[0] if n > 1 else 2)
        laws = draw_laws(sorted({permute(r, g) for r in (row, other) for g in group}))
        assert sum(row) == n
        a, b = (average(laws, r, group) for r in (row, other))
        assert check_pair(group, row, other, a, b) == n

    print(
        f"{examples} profile constructions through six states passed exact overlap checks."
    )
    print(
        f"All {pairs} inequivalent pairs across 30 subgroups of S4 passed through N=6."
    )
    print(
        f"{different_profiles} pairs had different profiles. {last} first differed at N."
    )
    print("Verified first difference N and total variation N!/N^N for N=1 through 6.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
