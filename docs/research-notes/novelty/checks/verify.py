"""Independent small checks for the literature comparisons, using Python 3.10+."""

from collections import Counter, defaultdict
from functools import reduce
from itertools import combinations, product
from operator import xor


def solutions(weights):
    # Return masks of negative arms. Slot one is the lowest bit.
    return [
        x
        for x in range(1 << len(weights))
        if sum(w * (1 - 2 * (x >> j & 1)) for j, w in enumerate(weights)) == 0
    ]


def read(row, pairs):
    return sum((((row >> i) ^ (row >> j)) & 1) << n for n, (i, j) in enumerate(pairs))


def matchings(indices):
    if not indices:
        yield ()
        return
    for j in range(1, len(indices)):
        for rest in matchings(indices[1:j] + indices[j + 1 :]):
            yield ((indices[0], indices[j]),) + rest


def lamp_check(weights):
    rows = solutions(weights)
    pairs = list(zip(range(0, 14, 2), range(1, 14, 2)))
    counts = Counter(read(x, pairs) for x in rows)
    assert counts == {w: 2 for w in range(128) if not w.bit_count() % 2}
    assert all((x ^ 16383) in rows for x in rows)
    cols = [sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in range(14)]
    assert len(set(cols + [c ^ ((1 << 128) - 1) for c in cols])) == 28
    # Pairings work iff all differences of distinct pinned rows are detected.
    pinned = [x for x in rows if x & 1 == 0]
    diffs = sorted({x ^ y for x, y in combinations(pinned, 2)})
    edges = {
        e: sum(read(d, [e]) << i for i, d in enumerate(diffs))
        for e in combinations(range(14), 2)
    }
    winners = []
    total = 0
    for matching in matchings(tuple(range(14))):
        total += 1
        seen = 0
        for e in matching:
            seen |= edges[e]
        if seen.bit_count() == len(diffs):
            winners.append(
                sorted(tuple(sorted((weights[i], weights[j]))) for i, j in matching)
            )
    assert total == 135135 and len(winners) == 16
    assert all(w == winners[0] for w in winners)
    projections = Counter(
        len({(x >> (2 * i) & 3, x >> (2 * j) & 3) for x in rows})
        for i, j in combinations(range(7), 2)
    )
    print(
        "S01 S13 S14",
        len(rows),
        "solutions, pair projections",
        dict(projections),
        "valid matchings",
        len(winners),
        "of",
        total,
        "one weight-pair multiset",
    )
    return rows


def circuit(rows, order):
    # F transition goes 9 to 14, G goes 10 to 13. Direct table lookup only.
    internal = [(0, 1), (2, 3), (4, 5), (6, 7), (10, 11)]
    local = {(read(x, internal), (x >> 8) & 1, (x >> 9) & 1): x for x in rows}
    assert len(local) == 128
    transfers = {}
    for (y, a, b), x in local.items():
        u = read(x, [(8, 13), (9, 12)])
        assert transfers.setdefault(y, u) == u
        assert u.bit_count() % 2 == y.bit_count() % 2
    table = []
    for z in range(8192):
        ys = [z & 31, (z >> 5) & 31]
        pins = [[], []]
        sign = 0
        for j, block in enumerate(order):
            t = len(pins[block])
            pins[block].append(sign)
            sign ^= (transfers[ys[block]] >> t) & 1
            if j < 3:
                sign ^= (z >> (10 + j)) & 1
        assert sign == z.bit_count() % 2
        table.append(sum(local[(ys[b], *pins[b])] << (14 * b) for b in range(2)))
    assert len(set(table)) == 8192
    for i in range(13):
        for z in range(8192):
            if (z >> i) & 1:
                table[z] ^= table[z ^ (1 << i)]
    degree = max(z.bit_count() for z, val in enumerate(table) if val)
    print("S17 S18", order, "max degree over 8192 inputs", degree)
    return degree


def orbits(m):
    # Burnside count. Each permutation acts linearly on normalized off-diagonal bits.
    from itertools import permutations

    positions = [(i, j) for i in range(1, m) for j in range(1, m) if i != j][1:]
    vec = {pair: 1 << i for i, pair in enumerate(positions)}
    total = fixed = 0
    for perm in permutations(range(m)):

        def entry(i, j, perm=perm):
            return vec.get((perm[i], perm[j]), 0)

        def switched(i, j):
            return entry(i, j) ^ entry(i, 0) ^ entry(0, j)

        pivots = {}
        for i, j in positions:
            v = switched(i, j) ^ switched(1, 2) ^ vec[i, j]
            while v:
                lead = v.bit_length()
                if lead not in pivots:
                    pivots[lead] = v
                    break
                v ^= pivots[lead]
        fixed += 1 << (len(positions) - len(pivots))
        total += 1
    assert fixed % total == 0
    return fixed // total


def four_range(values):
    return {
        values[x] ^ values[y] ^ values[z] ^ values[x ^ y ^ z]
        for x, y, z in product(range(len(values)), repeat=3)
    }


def quartets():
    weights = (78, 54, -91, 99, 19, -23, -1, -143)
    pairs = list(zip(range(0, 16, 2), range(1, 16, 2)))
    arms = tuple(c for i, a in enumerate(weights) for c in (a, weights[(i + 1) % 8]))
    rows = defaultdict(list)
    for x in solutions(arms):
        if not x & 1:
            w = read(x, pairs)
            a = sum(((x >> (2 * j)) & 1) << (7 - j) for j in range(8))
            rows[w].append(a)
    assert len(rows) == 128 and sum(map(len, rows.values())) == 161
    assert max(map(len, rows.values())) == 3
    # First-arm positions are stored high bit first, the lamp positions low bit first.
    projections = {
        (w & 0b10111101, (r >> 6) & 1, (r >> 4) & 1)
        for w, group in rows.items()
        for r in group
    }
    assert len(projections) == 161
    print(
        "V04", len(projections), "distinguishable with six letters and two comparisons"
    )
    all_outcomes = Counter()
    balanced = Counter()
    for a, b, c in combinations(sorted(rows), 3):
        d = a ^ b ^ c
        if d <= c:
            continue
        outputs = {reduce(xor, v) for v in product(*(rows[x] for x in [a, b, c, d]))}
        all_outcomes.update(outputs)
        if (a | b | c | d) == 255 and not (a & b & c & d):
            balanced.update(outputs)
        if 79 in outputs:
            assert len({x & 1 for x in (a, b, c, d)}) == 1
    assert (len(all_outcomes), len(balanced)) == (32, 31)
    assert all_outcomes.keys() - balanced.keys() == {79} and all_outcomes[79] == 216
    print(
        "D06",
        len(all_outcomes),
        len(balanced),
        "outlier 01001111 forced in",
        all_outcomes[79],
    )


def query_checks(b):
    from functools import cache

    a = solutions((5, -13, -31, -9, -9, 5, -19, 45, 33, -13, -59, -7, 43, 33))
    both = tuple(a + b)
    assert len(set(both)) == len(both) == 256
    masks = [
        sum(3 << (2 * i) for i in range(7) if subset >> i & 1) for subset in range(128)
    ]
    masks.sort(key=int.bit_count)
    site_masks = [3 << (2 * i) for i in range(7)]

    def fixed(rows):
        return next(
            m.bit_count() // 2 for m in masks if len({r & m for r in rows}) == len(rows)
        )

    @cache
    def can_solve(rows, budget):
        if len(rows) <= 1:
            return True
        if len(rows) > 4**budget:
            return False
        for m in site_masks:
            groups = defaultdict(list)
            for row in rows:
                groups[row & m].append(row)
            if len(groups) > 1 and all(
                can_solve(tuple(g), budget - 1) for g in groups.values()
            ):
                return True
        return False

    costs = {}
    for m in masks:
        counts = Counter(x & m for x in both)
        for x in both:
            if counts[x & m] == 1:
                costs.setdefault(x, m.bit_count() // 2)
    assert Counter(costs.values()) == {3: 84, 4: 172}
    assert [fixed(s) for s in (a, b, both)] == [4, 4, 6]
    assert not can_solve(both, 4) and can_solve(both, 5)
    print("V02", dict(Counter(costs.values())), "adaptive 5, fixed 6, each model 4")

    # The same seven sites now have side information available for decoding.
    pairs = list(zip(range(0, 14, 2), range(1, 14, 2)))
    distribution = Counter()
    for switch in sorted(m for m in masks if not (m & 1)):
        records = a + [x ^ switch for x in b]
        if len(set(records)) < 256:
            distribution["overlap"] += 1
            continue
        groups = defaultdict(list)
        for row in records:
            groups[read(row, pairs)].append(row)
        assert len(groups) == 64
        assert {fixed(g) for g in groups.values()} == {2}
        cost = next(
            m.bit_count() // 2
            for m in masks
            if all(len({x & m for x in g}) == 4 for g in groups.values())
        )
        if switch == sum(site_masks[i - 1] for i in (2, 5, 6, 7)):
            assert cost == 7
        distribution[cost] += 1
    assert distribution == {6: 9, "overlap": 41, 5: 13, 7: 1}
    print("V14 fixed minimum at each relative switch", dict(distribution))


def quadratic_test():
    # Coordinates are in the order 12, 13, 14, 23, 24, 34.
    pairs = list(combinations(range(4), 2))
    table = [
        sum(((x >> i) & (x >> j) & 1) << k for k, (i, j) in enumerate(pairs))
        for x in range(16)
    ]
    values = four_range(table)

    def vanishes(mask):
        a, b, c, d, e, f = [(mask >> i) & 1 for i in range(6)]
        return (a * f ^ b * e ^ c * d) == 0

    assert len(values) == 36 and all(map(vanishes, values)) and not vanishes(33)
    print(
        "D01 test of an interpolation shortcut", len(values), "sums, all on the quadric"
    )


def windmills(p):
    k = 1 << p
    q = 2 * (k // 6)
    assert p >= 4 and q >= 4 and q % 2 == 0
    edges = []
    # Hub indices are 0,...,q-1. Give every hub a triangle and the first any excess.
    for i in range((k - q) // 2):
        hub, leaf = i % q, q + 2 * i
        edges.extend([(hub, leaf), (hub, leaf + 1), (leaf, leaf + 1)])
    cycle = list(range(q))
    if q % 4 == 0:
        cycle.insert(1, q)
    edges.extend(zip(cycle, cycle[1:] + cycle[:1]))
    assert len(edges) == (3 * k - q) // 2 + int(q % 4 == 0)
    assert len(edges) % 2 == 1
    assert 3 * (len(edges) - 2) < 4 * k <= 3 * len(edges)
    support = [(1 << u) | (1 << v) for u, v in edges]
    bits = [sum(1 << i for i in range(k) if (i >> j) & 1) for j in range(p)]
    observed = bits + [reduce(xor, bits)]
    assert {b.bit_count() for b in observed} == {k // 2}
    columns = support + [0] + [c for b in observed for c in (0, b)]
    assert len(columns) % 2 == 0 and all(c.bit_count() % 2 == 0 for c in columns)
    assert reduce(xor, columns) == 0
    assert sum(k // 4 - c.bit_count() // 2 for c in columns) % 2 == 1
    pivots = {}
    for c in columns:
        if c & 1:
            c ^= (1 << k) - 1
        while c:
            lead = c.bit_length()
            if lead not in pivots:
                pivots[lead] = c
                break
            c ^= pivots[lead]
    assert len(pivots) == k - 2
    print("J15 windmills", p, k, q, len(columns), len(pivots))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rows_a = lamp_check((5, 13, 31, 9, 9, 5, 19, 45, 33, 13, 59, 7, 43, 33))
    rows_b = lamp_check((1, 13, 3, 27, 7, 13, 15, 41, 15, 67, 19, 35, 19, 41))
    counts = [orbits(m) for m in range(3, 7)]
    assert counts == [2, 6, 36, 928]
    print("S04 Burnside orbit counts only", counts)
    assert circuit(rows_a, (0, 0, 1, 1)) == 6
    assert circuit(rows_a, (0, 1, 0, 1)) == 8
    # k = 5. The active half has labels from the affine basis 0,1,2,4,8,16.
    colors = [
        [
            1
            if x & 1
            else 2
            if x & 2
            else 4
            if x & 4
            else 8
            if x & 8
            else 16
            if x & 16
            else 0
            for x in range(32)
        ],
        [1 if x & 1 else 2 if x & 2 else [0, 4, 8, 16][x >> 2] for x in range(16)],
        [0, 0, 1, 1, 2, 4, 8, 16],
    ]
    sizes = [len(four_range([0] * len(c) + c)) for c in colors]
    assert sizes == [16, 17, 21]
    print("D01 D02 upper examples k=5, m=6,5,4", sizes)
    assert four_range([1, 2, 4, 4] + [0] * 12) == set(range(7))
    print("D03 four-flat witness missing only 111")
    quartets()
    query_checks(rows_b)
    quadratic_test()
    print("J15 p, rows, hubs, arms, pinned rank")
    for parameter in range(4, 13):
        windmills(parameter)
