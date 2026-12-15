"""Compare two exact algorithms for fans with distance constraints.

Scope: positive base_min and k, closed bands of squared separations, labeled tips.
No extra nonbonded or embedding constraints.  The fast algorithm is a
Python translation of the clamp / signed parity criterion. The reference
separately cuts parameter space wherever an endpoint is a circle root.
It evaluates every sign word at every cut and every intervening open
interval, joining adjacent pieces along equal words or coincident poses.
All calculations, including random generation of exact witnesses, are
rational. No call to Lean, numerical optimizer, or external library.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import pairwise
from random import Random


def event(a, b, d):
    den = 4 * a * b - (a + b - d) ** 2
    return 4 - Q(4 * a * b * d, den) if den else Q(4)


def fast_allowed(M, a, b, lo, hi):
    # Signed squares compared in the same order as the two gateM bounds.
    def threshold(d):
        v = M * (a + b - d) - 2 * a * b
        return v * abs(v)

    r = 4 * a * b * (M - a) * (M - b)
    assert r >= 0
    left, right = threshold(hi), threshold(lo)
    return [par for par, v in enumerate((r, -r)) if left <= v <= right]


def clamp_solution(base_min, base_max, k, contacts):
    # Prediction independent of the reference arrangement and component search.
    h = min(base_max, 4 - max(k))
    for i, j, lo, hi in contacts:
        a, b = k[i], k[j]
        h = min(h, event(a, b, max(lo, min(hi, abs(a - b)))))
    if h < base_min:
        return None, 0, {}
    M = 4 - h
    adjacency = [[] for _ in k]
    for i, j, lo, hi in contacts:
        choices = fast_allowed(M, k[i], k[j], lo, hi)
        if not choices:
            return None, 0, {}
        if len(choices) == 1:
            adjacency[i].append((j, choices[0]))
            adjacency[j].append((i, choices[0]))

    # Each balanced signed connected component may be flipped as a whole.
    parity = {}
    groups = []
    for i in range(len(k)):
        if i in parity:
            continue
        parity[i] = 0
        mask = 0
        queue = [i]
        for u in queue:
            mask |= 1 << u
            for v, w in adjacency[u]:
                expected = parity[u] ^ w
                if v in parity:
                    if parity[v] != expected:
                        return None, 0, {}
                else:
                    parity[v] = expected
                    queue.append(v)
        groups.append(mask)
    live = sum(1 << j for j, kj in enumerate(k) if kj < M)
    visible = sum(bool(mask & live) for mask in groups)
    # Enumerate predicted groups only to compare the entire partition.
    labels = {sum(bit << j for j, bit in parity.items())}
    for mask in groups:
        labels |= {word ^ mask for word in labels}
    partition = defaultdict(set)
    for word in labels:
        partition[word & live].add(word)
    assert len(partition) == 1 << visible
    return h, 1 << visible, {w: min(g) for g in partition.values() for w in g}


def boundary_equations(a, b, x):
    # Let d be the squared chord between the two tip coordinates.
    # Using the chord geometry of the circle on the AB perpendicular bisector:
    # f(d) = M*d^2 + (4ab-2M(a+b))*d + M*(a-b)^2, M = 4-s.
    # For fixed d=x this gives affine f(x) and f'(x)/2 as functions of M.
    return x * x - 2 * (a + b) * x + (a - b) ** 2, 4 * a * b * x, x - a - b, 2 * a * b


def compare_roots(M, coeffs):
    # Return signs(x - smaller root, x - larger root), including multiplicity.
    u, v, w, z = coeffs
    f = M * u + v
    if f < 0:
        return 1, -1
    side = M * w + z
    if f > 0:
        assert side
        return (-1, -1) if side < 0 else (1, 1)
    if side < 0:
        return 0, -1
    if side > 0:
        return 1, 0
    return 0, 0


def components_by_intervals(base_min, base_max, k, contacts, stats):
    h = min([base_max] + [4 - x for x in k])
    if h < base_min:
        stats["empty_parameter_band"] += 1
        return None, 0, {}
    cuts = {base_min, h}
    equations = []
    for i, j, lo, hi in contacts:
        row = tuple(boundary_equations(k[i], k[j], d) for d in (lo, hi))
        equations.append((i, j, row))
        for u, v, w, z in row:
            start, end = (4 - base_min) * u + v, (4 - h) * u + v
            if start * end < 0:
                # Exact inverse interpolation. Includes negative and zero bounds.
                cuts.add(base_min + Q((h - base_min) * start, start - end))
            if u == v == 0:
                # Persistent zero root; include changes of its derivative sign.
                start, end = (4 - base_min) * w + z, (4 - h) * w + z
                if start * end < 0:
                    cuts.add(base_min + Q((h - base_min) * start, start - end))
    grid = sorted(cuts)
    samples = sorted(cuts | {Q(x + y, 2) for x, y in pairwise(grid)})
    stats["reference_cuts"] += len(cuts)
    stats["reference_samples"] += len(samples)
    stats["reference_sign_checks"] += len(samples) * (1 << len(k))
    adjacency = defaultdict(list)
    previous = {}
    last = None
    for t, s in enumerate(samples):
        M = 4 - s
        allowed = []
        for i, j, (low, high) in equations:
            lo = compare_roots(M, low)
            hi = compare_roots(M, high)
            allowed.append((i, j, tuple(lo[r] <= 0 <= hi[r] for r in range(2))))
        active = {}
        for word in range(1 << len(k)):
            if all(bits[((word >> i) ^ (word >> j)) & 1] for i, j, bits in allowed):
                active[word] = (t, word)
        if active:
            last = s
            stats["valid_reference_nodes"] += len(active)
        if t % 2 == 1:
            assert set(active) <= set(previous)  # closed bands
        elif t:
            assert set(previous) <= set(active)
        for w, node in active.items():
            adjacency[node]
            if w in previous:
                adjacency[node].append(previous[w])
                adjacency[previous[w]].append(node)
            # In a frame fixed by A,B,C, the only way two words can meet
            # is a vanishing tip height. Check all one-bit contacts explicitly.
            for j, kj in enumerate(k):
                if kj * (M - kj) == 0:
                    other = active[w ^ (1 << j)]
                    adjacency[node].append(other)
                    stats["flat_links_directed"] += 1
        previous = active

    # Count actual connected components of this stratified one-dimensional space.
    seen = set()
    components = []
    for node in adjacency:
        if node in seen:
            continue
        seen.add(node)
        queue = [node]
        for current in queue:
            for other in adjacency[current]:
                if other not in seen:
                    queue.append(other)
                    seen.add(other)
        components.append({word for _, word in queue})
    assert sum(map(len, components)) == len({w for _, w in seen}), "split sign word"
    return last, len(components), {w: min(g) for g in components for w in g}


def targeted():
    halves = Q(1, 2)
    for cs in (
        [],
        [(0, 0, 0, 0)],
        [(0, 0, 1, 2)],
        [(0, 1, 0, 0)],
        [(0, 1, 2, 2)],
        [(0, 1, 2, 3), (0, 1, 0, 1)],
        [(0, 1, 4, 4)],
        [(0, 1, 1, 4), (1, 2, 1, 4), (2, 0, 1, 4)],
    ):
        yield 1, 3, [1, 1, 1], cs
    yield 1, 3, [1, 2], [(0, 1, Q(1, 3), Q(1, 3))]
    yield 1, 3, [1, 2], [(0, 1, Q(1, 3), halves), (1, 0, 2, 3)]
    yield 1, 3, [1, 2], [(0, 1, halves, halves), (0, 0, 0, 0)]
    yield 1, 3, [1, 2], [(0, 1, 1, 1)]
    yield 1, 3, [1, 2], [(0, 1, Q(1, 3), halves), (1, 0, Q(3, 2), 2)]
    yield 1, 1, [1, 2], [(0, 1, 0, 0)]
    yield 1, 1, [3, 3], [(0, 1, 0, 0)]
    yield 1, 2, [Q(1, 10**8), Q(3, 2)], [(0, 1, 1, Q(7, 4))]
    yield 1, 3, [1, 2, 2], [(0, 1, 1, 1), (2, 1, 0, 0)]
    yield 1, 3, [Q(1), Q(1) + Q(1, 10**12)], [(0, 1, 0, Q(1, 10**13))]
    yield (
        Q(1, 100),
        4,
        [Q(7, 10), Q(7, 10), Q(7, 10)],
        [(0, 1, 0, 0), (1, 2, 0, 0), (0, 2, 1, 2)],
    )


def draw(rng, mode):
    n = rng.randrange(1, 7)
    twist = rng.randrange(0, 6)
    m = rng.randrange(0, 2 * n + 3)
    if mode in (0, 1, 2, 3):
        # Exactly feasible witnesses constructed from independent rational
        # circle coordinates, including ties and a variable number of flat tips.
        M = rng.choice([Q(1), Q(3, 2), Q(2), Q(5, 2), Q(3), Q(7, 2)])
        s = 4 - M
        pool = [Q(1, 3), Q(2, 3), Q(1), Q(2), Q(3), Q(1, 2)]
        if mode == 0 or twist == 1:
            pool += [Q(0)] * 3
        t = [rng.choice(pool) * rng.choice([-1, 1]) for _ in range(n)]
        if mode == 1:
            t = [rng.choice([-1, 1]) * t[0] for _ in t]
        k = [M / (1 + x * x) for x in t]
        base_min = rng.choice([s, s / 2, s / 3, s / 5])
        base_max = rng.choice([s, (4 + s) / 2, Q(4), Q(5)])
    else:
        base_min = Q(rng.randint(1, 9), rng.choice([2, 3, 4, 5, 7, 10]))
        base_max = rng.choice(
            [
                base_min,
                Q(4),
                base_min + Q(rng.randint(1, 8), 6),
                Q(rng.randint(1, 13), 4),
            ]
        )
        k = [Q(rng.randint(1, 10), rng.choice([2, 3, 4, 5, 7])) for _ in range(n)]
        if mode in (4, 5):
            # Whole admissible sweep; clips at the maximal tip.
            k = [Q(rng.randint(1, 14), 5) for _ in k]
            base_min, base_max = Q(1, 7), Q(4)
        if mode == 5:
            k = [k[0]] * n
        if mode == 6:
            pool = sorted(set(k))
            k = [rng.choice(pool) for _ in k]
    contacts = []
    for row in range(m):
        i, j = rng.randrange(n), rng.randrange(n)
        if n > 1 and rng.random() < 0.68:
            j = (i + rng.randrange(1, n)) % n
        if contacts and rng.random() < 0.17:
            i, j = contacts[-1][1], contacts[-1][0]
        if mode in (0, 1, 2, 3):
            # The heights are t[j]*k[j]/sqrt(M), ordinates differ by
            # (k[j]-k[i])/sqrt(M). No root/event formula in witness generation.
            D = ((k[i] - k[j]) ** 2 + (t[i] * k[i] - t[j] * k[j]) ** 2) / M
            eps = rng.choice([Q(0), Q(0), Q(1, 10**7), Q(1, 4), Q(1, 2), Q(5)])
            lo = rng.choice([D - eps, D, Q(0)])
            hi = rng.choice([D + eps, D, Q(5)])
            if mode == 3 and row == m - 1:
                lo, hi = D + Q(1, 10**8), D + Q(1, 10**6)
        else:
            pool = [
                Q(0),
                Q(0),
                Q(1),
                Q(5),
                abs(k[i] - k[j]),
                Q(rng.randrange(-2, 22), 5),
            ]
            lo, hi = sorted([rng.choice(pool), rng.choice(pool)])
            if twist == 0:
                lo, hi = hi, lo
            if twist == 2:
                lo = hi
            if twist == 5:
                lo = Q(0)
        contacts.append((i, j, lo, hi))
    return base_min, base_max, k, contacts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("cases", nargs="?", type=int, default=12000)
    parser.add_argument("seed", nargs="?", type=int, default=142857)
    args = parser.parse_args()
    if args.cases < 0:
        parser.error("cases must be nonnegative")
    if not __debug__:
        parser.error("run without Python optimization to keep all audit checks enabled")
    # A direct call with integer bounds must not round an interior event.
    integers = 1, 3, [1, 2], [(0, 1, 2, 3)]
    expected = Q(12, 7), 2, {1: 1, 2: 2}
    assert clamp_solution(*integers) == expected
    assert components_by_intervals(*integers, Counter()) == expected
    random_cases, seed = args.cases, args.seed
    rng = Random(seed)
    stats = Counter()

    def inputs():
        for sample in targeted():
            yield "targeted", sample
        for r in range(random_cases):
            yield r % 8, draw(rng, r % 8)

    for index, (mode, (base_min, base_max, k, edges)) in enumerate(inputs()):
        base_min, base_max = Q(base_min), Q(base_max)
        k = list(map(Q, k))
        edges = [(i, j, Q(lo), Q(hi)) for i, j, lo, hi in edges]
        data = base_min, base_max, k, edges
        predicted = clamp_solution(*data)
        reference = components_by_intervals(*data, stats)
        if predicted != reference or (mode in (0, 1, 2) and reference[0] is None):
            raise AssertionError((seed, index, mode, data, predicted, reference))
        stats["cases"] += 1
        stats["targeted"] += mode == "targeted"
        stats["empty_edges"] += not edges
        stats["contacts"] += len(edges)
        stats["equal_k"] += len(set(k)) != len(k)
        stats["loop"] += any(i == j for i, j, _, _ in edges)
        stats["repeated"] += len({tuple(sorted((i, j))) for i, j, _, _ in edges}) < len(
            edges
        )
        stats["equality_bound"] += any(lo == hi for _, _, lo, hi in edges)
        stats["zero_bound"] += any(not lo or not hi for _, _, lo, hi in edges)
        stats["unordered_band"] += any(lo > hi for _, _, lo, hi in edges)
        stats["zero_denominator"] += any(
            4 * k[i] * k[j] == (k[i] + k[j] - max(lo, min(hi, abs(k[i] - k[j])))) ** 2
            for i, j, lo, hi in edges
        )
        s, count, partition = reference
        stats["feasible"] += s is not None
        stats["infeasible"] += s is None
        if s is not None:
            stats["flat_end"] += s == 4 - max(k)
            stats["interior_end"] += base_min < s < min(base_max, 4 - max(k))
            stats["multiple_classes"] += count > 1
            stats["merging_signs"] += len(partition) > count
            stats["max_classes"] = max(stats["max_classes"], count)
    print(f"seed={seed} random={random_cases} mismatches=0")
    for name, val in sorted(stats.items()):
        print(f"{name}={val}")


if __name__ == "__main__":
    main()
