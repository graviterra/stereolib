"""Exact four-input census and explicit second-derivative range witnesses.

All census counts are subspace counts modulo affine additions and
invertible output changes. Affine changes of input accelerate the count
but every orbit contributes with its full multiplicity.
"""

import json
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, prod

from check_vanishing_flats import evaluations, nonbasis, normalized, planes, rank


def gaussian(n, k):
    """Number of k-dimensional binary subspaces of an n-dimensional space."""
    return prod(2**n - 2**i for i in range(k)) // prod(2**k - 2**i for i in range(k))


def two_spaces(vectors):
    """Each 2-space has a unique pair of smallest nonzero vectors."""
    for a, b in combinations(vectors, 2):
        if a ^ b > b:
            yield a, b


def input_generators():
    """Permute the scalar functions modulo affine terms by input changes."""
    points = range(16)
    free = nonbasis(points)
    # A shift, a coordinate cycle, an adjacent swap and a shear.
    for transform in (
        lambda x: x ^ 1,
        lambda x: ((x << 1) & 15) | (x >> 3),
        lambda x: (x & 12) | ((x & 1) << 1) | ((x & 2) >> 1),
        lambda x: x ^ ((x & 1) << 1),
    ):
        images = [0]
        for p in free:
            image = normalized({transform(p)}, free)
            images += [x ^ image for x in images]
        assert len(set(images)) == 2048
        yield images


def orbits():
    """Find the connected components of the action on two-spaces."""
    permutations = list(input_generators())
    seen = bytearray(1 << 22)
    for a, b in two_spaces(range(1, 2048)):
        if seen[(a << 11) | b]:
            continue
        queue = [(a, b)]
        seen[(a << 11) | b] = 1
        for x, y in queue:
            for image in permutations:
                i, j = image[x], image[y]
                u, v, _ = sorted((i, j, i ^ j))
                key = (u << 11) | v
                if not seen[key]:
                    seen[key] = 1
                    queue.append((u, v))
        yield a, b, len(queue)


def classes(cells, column):
    """Split planes with identical outputs on a further output bit."""
    return tuple(c & ~column for c in cells) + tuple(c & column for c in cells)


@cache
def statistics(mask):
    """Range size and least number of pairs for a nonzero difference in it."""
    values = [i for i in range(mask.bit_length()) if mask & (1 << i)]
    return len(values), min(
        sum(bool(mask & (1 << (v ^ c))) for v in values) // 2 for c in values if c
    )


def count_range(hist, cells, weight):
    mask = sum(1 << i for i, cell in enumerate(cells) if cell)
    data = statistics(mask)
    hist[data] += weight
    return data[0]


def small_fifth(cells, columns, pivots, weight, flags):
    """Extend a small 4-space once by each nonzero coset of the quotient."""
    for w in range(1, 2048):
        if w & pivots:
            continue
        outputs = classes(cells, columns[w])
        if sum(map(bool, outputs)) > 21:
            continue
        missing = [i for i, cell in enumerate(outputs) if not cell]
        pairs = Counter(i ^ j for i, j in combinations(missing, 2))
        # Such a map has >=11 missing outputs. Among 31 differences
        # at least one must index two or more missing pairs.
        small_projections = sum(n >= 2 for n in pairs.values())
        assert small_projections > 0
        flags[32 - len(missing), small_projections] += weight


def census():
    """Double count flags of ranks 2 and k in the 11-dimensional quotient."""
    rows, columns = evaluations(4)
    # Add a position for a degenerate plane, always evaluating to zero.
    full = (1 << (len(rows) + 1)) - 1
    counts = {k: Counter() for k in (2, 3, 4)}
    orbit_sizes = []
    flags = Counter()
    for a, b, weight in orbits():
        assert a.bit_length() < b.bit_length()
        orbit_sizes.append(weight)
        base = classes(classes((full,), columns[a]), columns[b])
        count_range(counts[2], base, weight)
        # The two pivot bits give a canonical complement for this base.
        pivots = (1 << (a.bit_length() - 1)) | (1 << (b.bit_length() - 1))
        free = [i for i in range(1, 2048) if not i & pivots]
        assert len(free) == 511
        triples = {x: classes(base, columns[x]) for x in free}
        for cells in triples.values():
            count_range(counts[3], cells, weight)
        for x, y in two_spaces(free):
            cells = classes(triples[x], columns[y])
            if count_range(counts[4], cells, weight) <= 14:
                assert x.bit_length() < y.bit_length()
                excluded = (
                    pivots | (1 << (x.bit_length() - 1)) | (1 << (y.bit_length() - 1))
                )
                small_fifth(cells, columns, excluded, weight, flags)
    assert sum(orbit_sizes) == gaussian(11, 2)
    report = {}
    for k, raw in counts.items():
        multiplicity = gaussian(k, 2)
        assert all(v % multiplicity == 0 for v in raw.values())
        hist = {key: v // multiplicity for key, v in sorted(raw.items())}
        assert sum(hist.values()) == gaussian(11, k)
        assert min(size for size, _ in hist) == 1 + comb(k + 1, 2) + (k == 4)
        assert min(local for _, local in hist) == k
        report[k] = {
            "total": sum(hist.values()),
            "size_minpairs_count": [[s, p, n] for (s, p), n in hist.items()],
        }
    low = []
    for (size, how_many), n in sorted(flags.items()):
        divisor = gaussian(4, 2) * how_many
        assert n % divisor == 0
        low.append([size, how_many, n // divisor])
    assert low == [[21, 21, 1260]]
    return {
        "two_space_orbit_sizes": sorted(orbit_sizes),
        "spaces": report,
        "rank_five_through_21_size_projections_count": low,
    }


def check_map(m, values, freiman=None):
    """Evaluate actual input planes. Check full rank and optional extra bit."""
    assert len(values) == 1 << m
    sums = {0}
    for a, b, c, d in planes(range(1 << m)):
        value = values[a] ^ values[b] ^ values[c] ^ values[d]
        sums.add(value)
        if freiman is not None and not value:
            assert freiman[a] ^ freiman[b] ^ freiman[c] ^ freiman[d] == 0
    k = max(values).bit_length()
    free = nonbasis(range(1 << m))
    coordinates = [
        normalized({x for x, v in enumerate(values) if v >> i & 1}, free)
        for i in range(k)
    ]
    if freiman is not None:
        coordinates.append(normalized({x for x, v in enumerate(freiman) if v}, free))
    assert rank((1 << len(coordinates)) - 1, coordinates, len(coordinates)) == len(
        coordinates
    )
    return sums


def selector(colors):
    """Assign colors in order of the first occupied bit. Last color at zero."""
    n = 1 << (len(colors) - 1)
    return [0] * n + [colors[(x & -x).bit_length() - 1] for x in range(n)]


def examples():
    report = {}
    for k in range(1, 8):
        target = {x for x in range(1 << k) if x.bit_count() <= 2}
        simplex = [1 << i for i in range(k)] + [0]
        assert check_map(k + 1, selector(simplex)) == target
        record = {"minimum": len(target)}
        if k >= 3:
            n = 1 << (k - 1)
            prefix = (1 << (k - 3)) - 1
            suffix = [0] + simplex[-4:-1]
            square = [0] * n + [
                (x & -x) if x & prefix else suffix[x >> (k - 3)] for x in range(n)
            ]
            assert check_map(k, square) == target | {7 << (k - 3)}
            record["equal_input_output"] = len(target) + 1
            if k <= 6:
                values = selector(simplex + [3])
                extras = {3 | 1 << i for i in range(2, k)}
                assert (
                    check_map(k + 2, values, [v == 3 for v in values])
                    == target | extras
                )
                record["extra_freiman_bit"] = len(target | extras)
        if k >= 5:
            n = 1 << (k - 2)
            prefix = (1 << (k - 5)) - 1
            a, b, c, d, e, f = simplex[-6:]
            colors = [a, a, b, b, c, d, e, f]
            extra = [0] * n + [
                (x & -x) if x & prefix else colors[x >> (k - 5)] for x in range(n)
            ]
            sums = check_map(k - 1, extra)
            assert target <= sums and len(sums) == len(target) + 5
            record["one_more_output"] = len(sums)
        report[k] = record
    return report


def local_examples():
    counts = {}
    for k in range(4, 9):
        # Use x=(w,t) with k-3 data bits and a selector, followed by a,b.
        base = selector([1 << i for i in range(k - 3)] + [0])
        values = [(v << 3) for v in base for _ in range(4)]
        values[:4] = [0, 1, 2, 7]
        assert max(values).bit_length() == k
        delta = check_map(k, values)
        partners = {v for v in delta if v ^ 4 in delta}
        assert partners == set(range(8))
        counts[k] = {"size": len(delta), "pairs_at_4": len(partners) // 2}
    return counts


def exterior_example():
    pairs = list(combinations(range(4), 2))
    values = [
        sum(((x >> i) & (x >> j) & 1) << h for h, (i, j) in enumerate(pairs))
        for x in range(16)
    ]
    delta = check_map(4, values)
    assert delta == {
        v
        for v in range(64)
        if sum((v >> i) & (v >> (5 - i)) & 1 for i in range(3)) % 2 == 0
    }
    assert len(delta) == 36
    return {
        "size": len(delta),
        "minimum_pairs": statistics(sum(1 << v for v in delta))[1],
    }


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    print(
        json.dumps(
            {
                "four_inputs": census(),
                "families": examples(),
                "local": local_examples(),
                "exterior": exterior_example(),
            },
            indent=2,
            sort_keys=True,
        )
    )
