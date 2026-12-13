"""Independent support, transversal, spectral and size checks for Walsh closure."""

import json
import sys
from collections import Counter
from itertools import combinations, permutations
from math import comb
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_sparse_closure import rank, scalar, word
from check_walsh_projection import example
from walsh_ring_closure import build, compile_table, witness

# Davydov, Marcugini and Pambianco, arXiv:1802.04214, Table 6.
SEVEN = [
    [15, 31, 43, 51, 55, 67, 85, 89, 101, 110, 121, 126],
    [15, 26, 29, 39, 43, 51, 70, 76, 85, 110, 120, 121],
    [6, 14, 15, 24, 43, 47, 48, 50, 51, 85, 108, 121],
    [13, 15, 22, 30, 42, 43, 48, 51, 55, 85, 108, 121],
    [15, 30, 43, 51, 54, 66, 85, 89, 101, 108, 120, 127],
]


def coverage(points):
    pairs = {}
    for i, j in combinations(range(len(points)), 2):
        pairs.setdefault(points[i] ^ points[j], []).append((1 << i) | (1 << j))
    return len(pairs), rank(
        a ^ b for rows in pairs.values() for a, b in combinations(rows, 2)
    )


def exhaust(k, size, prefix):
    """Count normalized sets, pruning only by the number of remaining pairs."""
    rest = sorted(set(range(1 << k)) - set(prefix))
    ranks = Counter()
    all_directions = (1 << k) - 1
    initial = 0
    for a, b in combinations(prefix, 2):
        initial |= 1 << (a ^ b)

    def visit(start, points, used):
        need = size - len(points)
        if used.bit_count() + comb(size, 2) - comb(len(points), 2) < all_directions:
            return comb(len(rest) - start, need)
        if not need:
            directions, dim = coverage(points)
            assert directions == all_directions
            ranks[dim] += 1
            return 1
        count = 0
        for i in range(start, len(rest) + 1 - need):
            x = rest[i]
            after = used
            for a in points:
                after |= 1 << (a ^ x)
            count += visit(i + 1, points + [x], after)
        return count

    count = visit(0, prefix, initial)
    assert count == comb((1 << k) - len(prefix), size - len(prefix))
    return count, dict(ranks)


def verify_arm(values):
    """Walsh butterflies over integers, and binary Möbius inversion on signs."""
    c = list(values)
    p = [int(x < 0) for x in c]
    for j in range(len(c).bit_length() - 1):
        step = 1 << j
        for i in range(len(c)):
            if i & step:
                p[i] ^= p[i - step]
                c[i - step], c[i] = c[i - step] + c[i], c[i - step] - c[i]
    assert all(i.bit_count() <= 2 for i, x in enumerate(p) if x)
    used = {i for i, x in enumerate(c) if x}
    assert len(used) in (1, 4)
    return used


def optimal(labels, points):
    """Compute the independent transversal min formula over all site subsets."""
    rows = {}
    for i, j, a, b in combinations(range(len(points)), 4):
        if points[i] ^ points[j] ^ points[a] ^ points[b]:
            continue
        row = sum(1 << x for x in (i, j, a, b))
        for y in (j, a, b):
            rows.setdefault(points[i] ^ points[y], set()).add(row)
    return min(
        len(labels)
        - mask.bit_count()
        + rank(
            row
            for i, x in enumerate(labels)
            if mask >> i & 1
            for row in rows.get(x, ())
        )
        for mask in range(1 << len(labels))
    )


def verify(result, *, full=False, minimum=False):
    labels = result["labels"]
    k = rank(labels)
    offset = int(result["offset"][::-1], 2)
    pts = result["frequencies"]
    samples = []
    words = set()
    for x in range(1 << k):
        signs = witness(result, x)
        assert len(signs) == len(result["coefficients"])
        assert all(abs(a) == abs(b) == 1 for a, b in signs)
        assert not sum(
            a * s + b * t
            for (a, b), (s, t) in zip(result["coefficients"], signs, strict=True)
        )
        w = word(labels, offset, x) + "Z" * result["forced_Z"]
        assert "".join("ZE"[a != b] for a, b in signs) == w
        words.add(w)
        samples.append([s for pair in signs for s in pair])
    supports = [verify_arm(col) for col in zip(*samples, strict=True)]
    used = set().union(*supports)
    assert used <= set(pts)
    if minimum:
        assert used == set(pts)
    if full:
        assert scalar(result) == words
        assert result["matched"] == optimal(labels, pts)
        assert len(pts) - k - 1 == result["matched"] + len(result["helpers"])
        assert result["forced_Z"] == max(0, len(result["helpers"]) - labels.count(0))
    return sum(map(len, supports))


def small():
    rand = Random(312877)
    count = patterns = 0
    for k in range(5):
        for _ in range(64):
            n = rand.randrange(max(2, k), 9)
            labels = [1 << j for j in range(k)]
            labels.extend(rand.randrange(1 << k) for _ in range(n - k))
            rand.shuffle(labels)
            mask = rand.randrange(1 << n)
            points = None
            if 0 < k <= 3 and rand.randrange(2):
                points = list(range(1 << k))
                rand.shuffle(points)
            result = build(labels, k, mask, frequencies=points)
            assert len(result["slots"]) <= 10
            verify(result, full=True)
            count += 1
            patterns += 4 ** len(result["slots"])
    for labels in permutations([0, 2, 4, 5]):
        for offset in range(16):
            result = build(labels, 3, offset, frequencies=range(8))
            assert not result["forced_Z"] and result["helpers"] == [labels.index(0)]
            verify(result, full=True)
            count += 1
            patterns += 4**4
    for labels, added in [([1, 2, 4], 1), ([1, 2, 3, 4], 0)]:
        result = build(labels, 3, frequencies=range(8))
        assert result["matched"] == len(labels) and result["forced_Z"] == added
        verify(result, full=True)
        count += 1
        patterns += 4 ** len(result["slots"])
    return {"small_plans": count, "sign_patterns": patterns}


def simplex():
    small_bounds = [
        next(
            m for m in range(k + 1, 32) if comb(m, 2) >= (1 << k) - 1 + 3 * (m - k - 1)
        )
        for k in range(1, 8)
    ]
    assert small_bounds == [2, 3, 5, 7, 10, 14, 19]
    five = exhaust(5, 10, [0, 1, 2, 4, 8, 16])
    six = exhaust(6, 14, [0, 1, 2, 3, 4, 5, 8, 16, 32])
    assert five == (14950, {3: 80}) and six == (3478761, {6: 460})
    reps = [[0, 1, 2, 4, 8, 16, 32, 64, *line] for line in SEVEN]
    assert all(coverage(b) == (127, 10) for b in reps)
    sizes = []
    for k in range(1, 8):
        pts = sorted(
            set(range(1 << (k // 2)))
            | {i << (k // 2) for i in range(1 << ((k + 1) // 2))}
        )
        if k == 7:
            pts = reps[0] + [5]
        assert coverage(pts) == ((1 << k) - 1, len(pts) - k - 1)
        sizes.append(len(pts))
        if k == 1:
            continue  # The molecular compiler requires at least two sites.
        result = build(range(1, 1 << k), k, frequencies=pts)
        assert result["forced_Z"] == 0 and result["matched"] == len(pts) - k - 1
        verify(result, minimum=True, full=k <= 3)
    assert sizes == [2, 3, 5, 7, 11, 15, 21]
    return {
        "collision_bounds": small_bounds,
        "five": five,
        "six": six,
        "seven_ranks": [coverage(b)[1] for b in reps],
        "minima_including_classification": sizes,
    }


def errors():
    for bad in [
        lambda: build([1, 1], 2),
        lambda: build([1, 2], 2, 4),
        lambda: build([0, 1], 1, frequencies=[0, 1, 1]),
        lambda: build([1, 2, 4, 8], 4, frequencies=[0, 1, 2, 4, 8, 15]),
        lambda: build([1, 2], 2, frequencies=[0, 1]),
        lambda: build([0, False], 0),
        lambda: build([1, 2], 2, max_sites=2),
        lambda: compile_table({"offset": "00", "generators": ["11", "11"]}),
        lambda: compile_table({"offset": "00", "generators": [], "frequencies": None}),
        lambda: compile_table({"offset": "00", "generators": ["1"]}),
        lambda: witness(build([1, 2], 2), 4),
    ]:
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("invalid request accepted")


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    errors()
    report = small() | simplex()
    for labels, k, points in [
        (range(1, 8), 3, [0, 1, 2, 3, 4]),
        (range(8, 15), 4, [0, 1, 2, 8, 9, 12]),
    ]:
        result = build(labels, k, frequencies=points)
        assert result["matched"] == 1 and not result["forced_Z"]
        assert verify(result, full=True, minimum=True) == 20
    _, data = example()
    report["32_site_total_spectrum"] = verify(compile_table(data), minimum=True)
    assert report["32_site_total_spectrum"] == 76
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
