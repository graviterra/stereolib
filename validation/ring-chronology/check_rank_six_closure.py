"""Replay the dimension-six construction from the rank-five finite cover.

Verify every ordered certificate, including the interval and disjoint-link
conditions. Test simultaneous splitting of every possible pair, contractions
with arbitrary binary lifts and the omitted affine configuration. The proof
for arbitrary input sizes uses the interval property, not sampling.
"""

import json
import sys
from collections import Counter
from itertools import pairwise, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_rank_five_closure import verify as verify_cover
from rank_five_closure import members, read_certificate
from rank_six_closure import (
    FILE,
    contraction,
    ordered_certificate,
    project,
    rank_six_checks,
    simple_checks,
    split_pairs,
)


def dependencies(labels, rows, rank, bound):
    """Eliminate by low pivots and check labels directly."""
    assert len(rows) == len(labels) - rank
    pivots = {}
    counts = Counter()
    for row in rows:
        assert 0 < row < 1 << len(labels)
        value = 0
        tmp = row
        while tmp:
            bit = tmp & -tmp
            i = bit.bit_length() - 1
            value ^= labels[i]
            counts[i] += 1
            tmp ^= bit
        assert value == 0
        while row and (row & -row) in pivots:
            row ^= pivots[row & -row]
        assert row
        pivots[row & -row] = row
    load = max(counts.values(), default=0)
    assert load <= bound
    return load


def ordered(labels, rows, k, unique):
    dependencies(labels, rows, 5, 3)
    occupied = set()
    histogram = Counter()
    for j in range(len(labels)):
        used = [i for i, row in enumerate(rows) if row >> j & 1]
        if len(used) != 3:
            continue
        active = [i for i in used if i >= k]
        histogram[len(active)] += 1
        for a, b in pairwise(active):
            assert a + 1 == b
            if unique:
                assert a not in occupied
                occupied.add(a)
    return histogram


def certificate():
    coverage = verify_cover()
    cover = read_certificate()
    found = {int(k): v for k, v in json.loads(FILE.read_text(encoding="ascii")).items()}
    odd = sum(1 << v for v in range(1, 32) if v.bit_count() % 2)
    assert set(found) == set(cover) - {odd}
    assert len(members(odd)) == 16
    assert ordered_certificate()[odd] == (cover[odd][0], ())
    histogram = Counter()
    loads = Counter()
    for mask, raw in found.items():
        assert ordered_certificate()[mask] == (cover[mask][0], raw)
        labels = members(mask)
        assert all(row > 0 and row & mask == row for row in raw)
        rows = [
            sum(1 << i for i, v in enumerate(labels) if row >> v & 1) for row in raw
        ]
        k = min(4, len(rows))
        histogram.update(ordered(labels, rows, k, True))
        # Simultaneous insertion is the most restrictive case for intervals.
        # Omitting a pair leaves its own original interval intact since no
        # other interval can use an internal link.
        groups = [(2 * i, 2 * i + 1) for i in range(len(labels))]
        after, moved = split_pairs(rows, groups)
        assert k == after
        ordered([v for v in labels for _ in range(2)], moved, k, False)
        for mode in (0, 1):
            # Every single label occurs; mode 1 also supplies every second copy.
            lifted = [32] + [v | (((i + v) % 2) << 5) for i, v in enumerate(labels)]
            if mode:
                lifted.extend([v ^ 32 for v in lifted[1:]])
            checks = simple_checks(lifted)
            loads[dependencies(lifted, checks, 6, 4)] += 1
    return {
        "covered_sets": coverage["sets"],
        "extensions": coverage["extensions"],
        "ordered_bases": len(found),
        "load_three_nonsink_counts": dict(sorted(histogram.items())),
        "simple_replay_max_loads": dict(sorted(loads.items())),
    }


def exceptional():
    """The projection kernel is always the line through the pivot."""
    for p in range(1, 64):
        images = [project(x, p) for x in range(64)]
        assert images.count(0) == 2 and images[p] == 0 and set(images) == set(range(32))
        for j in range(6):
            assert all(
                images[x ^ (1 << j)] == images[x] ^ images[1 << j] for x in range(64)
            )
    # The omitted set has size 16. Badness at every pivot of m>=17
    # labels would put the m-1 independent pair indicators in rank six.
    odd = [v for v in range(1, 32) if v.bit_count() % 2]
    assert len(odd) > 6
    for extra in range(17):
        labels = [32] + odd + [v | 32 for v in odd[:extra]]
        assert contraction(labels)[0] != 0
        dependencies(labels, simple_checks(labels), 6, 4)


def chain_effect():
    """All local incidence patterns under simultaneous predecessor XOR.

    Consecutive zeroes may be compressed to one without changing either
    load. With at most three ones this leaves at most seven entries.
    Only the last entry can be a sink.
    """
    count = 0
    for size in range(1, 8):
        for pattern in product((0, 1), repeat=size):
            if any(a == b == 0 for a, b in pairwise(pattern)):
                continue
            for load in range(sum(pattern), 4):
                if load == 3:
                    active = [j for j, v in enumerate(pattern[:-1]) if v]
                    if any(b != a + 1 for a, b in pairwise(active)):
                        continue
                new = pattern[0] + sum(a ^ b for a, b in pairwise(pattern))
                assert load - sum(pattern) + new <= 4
                count += 1
    return count


def duplicates():
    units = [1 << j for j in range(6)]
    extras = [x for x in range(1, 64) if x not in units]
    for size in range(6, 64):
        labels = units + extras[: size - 6]
        copies = [0] + labels + [0] + labels[::-1] + labels[::3]
        generators = [
            sum(((v >> j) & 1) << i for i, v in enumerate(copies)) for j in range(6)
        ]
        rows = rank_six_checks(generators, len(copies))
        dependencies(copies, rows, 6, 4)


def verify():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    report = certificate()
    exceptional()
    duplicates()
    report.update(
        exceptional_replays=17, repeated_replays=58, chain_patterns=chain_effect()
    )
    return report


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
