"""Reject independent ternary sampling of a given D9 orbit histogram.

The specific fourteen-class target has more than nine classes. A
representation would need exactly three active controls.

Drop zero-probability states and merge identical changes. A positive-mass
reference setting gives the zero word, whose orbit is a singleton.
Pick one nonzero change per active control. The binary restriction is a
cut graph with the controls and one pin as vertices. Each non-isolated
vertex has degree at least four (its singleton cut is a possible word,
including for the pin by taking the complement). With nine edges there
are at most four such vertices. If there are four active controls the
pin is always isolated; every selection of four changes sums to zero.
Varying any one change shows that each control has just one nonzero change.
There would then be at most eight words, since complementing all four
bits leaves every word unchanged.

The verifier accepts only an exclusion. Its intervals enclose real-valued
tuple masses multiplied by 16000, without assuming rational probabilities.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import prod

ORDER = (0, 8, 7, 6, 3, 4, 5, 1, 2)
SCALE = 1000


def dihedral(w):
    return min(
        sum(((w >> j) & 1) << ((s * j + k) % 9) for j in range(9))
        for s in (-1, 1)
        for k in range(9)
    )


KEY = [dihedral(w) for w in range(512)]


def histogram(order):
    result = []
    for mask in range(512):
        if all(
            sum((mask >> order[i]) & 1 for i in group) % 2 == 0
            for group in (
                (0, 1, 2),
                (3, 4, 5),
                (6, 7, 8),
                (0, 3, 6),
                (1, 4, 7),
                (2, 5, 8),
            )
        ):
            result.append(KEY[mask])
    assert len(result) == 16
    return tuple(sorted(result))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def candidates(profile):
    """All normalized representations with three active controls."""
    classes = set(profile)
    legal = {w for w in range(512) if KEY[w] in classes}
    changes = legal - {0}
    compatible = {x: sum(1 << v for v in changes if (x ^ v) in legal) for x in legal}
    avoid = {x: sum(1 << v for v in changes if not v & x) for x in range(512)}
    for na, nb, nc in ((3, 3, 2), (3, 3, 3)):
        if na * nb * nc < len(classes):
            continue
        # Put the least orbit in A first and normalize by a single D9 action.
        # When sizes tie, we may choose the least orbit across A and B.
        for a in classes - {0}:
            for extra in combinations(sorted(changes - {a}), na - 2):
                if extra and KEY[extra[0]] < a:
                    continue
                A = (0, a, *extra)
                allowed_b = compatible[a]
                for v in extra:
                    allowed_b &= compatible[v]
                for tail in combinations(bits(allowed_b), nb - 1):
                    if na == nb and min(KEY[b] for b in tail) < a:
                        continue
                    B = (0, *tail)
                    # A third assembly must vanish wherever both A and B act.
                    intersection = (a | A[-1]) & (B[1] | B[-1])
                    allowed_c = avoid[intersection]
                    ab = tuple(x ^ y for x in A for y in B)
                    for word in ab:
                        allowed_c &= compatible[word]
                    if allowed_c.bit_count() < nc - 1:
                        continue
                    first = {KEY[w] for w in ab}
                    if len(first) + len(ab) * (nc - 1) < len(classes):
                        continue
                    covers = {c: {KEY[w ^ c] for w in ab} for c in bits(allowed_c)}
                    for rest in combinations(covers, nc - 1):
                        if first.union(*(covers[c] for c in rest)) == classes:
                            yield A, B, (0, *rest)


@lru_cache(None)
def swaps(shape):
    """Every control-coordinate exchange preserves products of tuple masses."""
    tuples = list(product(*(range(n) for n in shape)))
    index = {t: i for i, t in enumerate(tuples)}
    result = []
    for u, v in combinations(tuples, 2):
        for j in range(len(shape)):
            if u[j] == v[j]:
                continue
            a = u[:j] + (v[j],) + u[j + 1 :]
            b = v[:j] + (u[j],) + v[j + 1 :]
            if a != v:
                result.append((index[u], index[v], index[a], index[b]))
    return tuple(result)


def data(factors, counts):
    labels = {}
    for i, setting in enumerate(product(*factors)):
        w = 0
        for change in setting:
            w ^= change
        labels.setdefault(KEY[w], []).append(i)
    assert labels.keys() == counts.keys()
    return tuple(map(len, factors)), tuple(
        (counts[k] * SCALE, tuple(g)) for k, g in labels.items()
    )


def rejected(shape, groups, stats):
    pairs = swaps(shape)
    size = prod(shape)
    upper = [0] * size
    for mass, indices in groups:
        for i in indices:
            upper[i] = mass

    def visit(lo, hi, depth):
        stats["boxes"] += 1
        stats["max_depth"] = max(stats["max_depth"], depth)
        for _ in range(30):
            change = False
            for mass, indices in groups:
                low = sum(lo[i] for i in indices)
                high = sum(hi[i] for i in indices)
                if low > mass or high < mass:
                    return True
                for i in indices:
                    l = max(lo[i], mass - high + hi[i])
                    h = min(hi[i], mass - low + lo[i])
                    if (l, h) != (lo[i], hi[i]):
                        lo[i], hi[i] = l, h
                        change = True
            for u, v, a, b in pairs:
                if not lo[u] or not lo[v]:
                    continue
                target = lo[u] * lo[v]
                limit = hi[a] * hi[b]
                if target > limit:
                    return True
                # Positive lower bounds on the left imply positive upper
                # bounds on the right, so all four divisions are safe.
                if lo[a] * hi[b] < target:
                    new = target // hi[b]
                    if new > lo[a]:
                        lo[a] = new
                        change = True
                if lo[b] * hi[a] < target:
                    new = target // hi[a]
                    if new > lo[b]:
                        lo[b] = new
                        change = True
                if hi[u] * lo[v] > limit:
                    new = (limit + lo[v] - 1) // lo[v]
                    if new < hi[u]:
                        hi[u] = new
                        change = True
                if hi[v] * lo[u] > limit:
                    new = (limit + lo[u] - 1) // lo[u]
                    if new < hi[v]:
                        hi[v] = new
                        change = True
            if not change:
                break
        i = max(range(size), key=lambda j: hi[j] - lo[j])
        if depth >= 21 or hi[i] - lo[i] <= 1:
            return False
        mid = (hi[i] + lo[i]) // 2
        left = hi.copy()
        left[i] = mid
        right = lo.copy()
        right[i] = mid
        return visit(lo.copy(), left, depth + 1) and visit(right, hi.copy(), depth + 1)

    return visit([0] * size, upper, 0)


def main():
    profile = histogram(ORDER)
    counts = Counter(profile)
    assert len(counts) == 14 and counts[111] == 3
    stats = Counter()
    seen = set()
    for factors in candidates(profile):
        shape, groups = data(factors, counts)
        stats[shape] += 1
        if (shape, groups) in seen:
            continue
        seen.add((shape, groups))
        assert rejected(shape, groups, stats), ("Inconclusive", factors)
    assert stats[(3, 3, 2)] == 730 and stats[(3, 3, 3)] == 4548
    assert len(seen) == 4814
    print("Excluded all candidates for", ORDER, "with counts", counts)
    print(dict(stats), len(seen), "ordered partitions")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
