"""Count paired-arm differences of four distinct cancelling E/Z reports.

Only the Python standard library is needed. Site 1 is the most significant
bit. Normalize its first arm positive. A negative sign or an E is one.
"""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

SAMPLE = (20, 63, 86, 130, 169, 192, 235)
BASE = Path(__file__).resolve().parents[2] / "docs/papers/data/direct-sections/examples"


def bits(x):
    return f"{x:08b}"


def word(x):
    return bits(x).translate(str.maketrans("01", "ZE"))


def solutions(folder):
    """Reconstruct from the height equation without using the stored signs."""
    coefficients = json.loads((folder / "compiled.json").read_text())["coefficients"]
    stored = json.loads((folder / "lifts.json").read_text())
    assert len(coefficients) == 8 and len(stored) == 128
    result = defaultdict(list)
    for signs in product((-1, 1), repeat=16):
        pairs = list(zip(signs[::2], signs[1::2], strict=True))
        height = sum(
            a * s + b * t for (s, t), (a, b) in zip(pairs, coefficients, strict=True)
        )
        if height or signs[0] < 0:
            continue
        w = sum((s != t) << (7 - i) for i, (s, t) in enumerate(pairs))
        assert w.bit_count() % 2 == 0
        assert [list(pair) for pair in pairs] in stored[word(w)]
        first = sum((s < 0) << (7 - i) for i, (s, _) in enumerate(pairs))
        result[w].append(first)
    assert len(result) == 128
    for w, rows in result.items():
        assert len(set(rows)) == len(rows) == len(stored[word(w)])
    return dict(sorted(result.items()))


def quartets(reports):
    """A sorted triple determines the fourth report. Count each set once."""
    for a, b, c in combinations(reports, 3):
        d = a ^ b ^ c
        if d > c and d in reports:
            yield a, b, c, d


def outcomes(rows, q):
    return frozenset(a ^ b ^ c ^ d for a, b, c, d in product(*(rows[w] for w in q)))


def pair_count(rows):
    """A second count joins equal report differences and divides by three."""
    groups = defaultdict(list)
    for a, b in combinations(rows, 2):
        for s, t in product(rows[a], rows[b]):
            groups[a ^ b].append((a, s ^ t))
    counts = Counter()
    for group in groups.values():
        for (a, r), (b, s) in combinations(group, 2):
            # In a fixed difference class two distinct report pairs are disjoint.
            if a != b:
                counts[r ^ s] += 1
    assert all(n % 3 == 0 for n in counts.values())
    return Counter({m: n // 3 for m, n in counts.items()})


def covering_sets(by_quartet, target):
    """All supports of size <=7 that cover the target, by branching on a missing mask."""
    masks = {frozenset(q): v for q, v in by_quartet.items()}
    options = {v: [] for v in target}
    for q, values in masks.items():
        for v in values:
            options[v].append(q)
    seen = set()

    def visit(rows):
        if rows in seen:
            return
        seen.add(rows)
        hit = set()
        for q in combinations(rows, 4):
            hit.update(masks.get(frozenset(q), ()))
        if hit == target:
            yield tuple(sorted(rows))
            return
        if len(rows) == 7:
            return
        value = min(target - hit, key=lambda v: (len(options[v]), v))
        for q in options[value]:
            if len(rows | q) <= 7:
                yield from visit(rows | q)

    return sorted(visit(frozenset()))


def punctured_cubes(by_quartet, target):
    """Check every affine 3-space of even words with one point removed.

    Four distinct cancelling quartets give at least three independent
    dependencies on the columns (1,word), so any winning seven reports
    lie in an affine cube. Use the first seven bits as free coordinates.
    """
    planes = list(quartets(range(8)))
    ranges = {q: sum(1 << v for v in values) for q, values in by_quartet.items()}
    goal = sum(1 << v for v in target)
    winners = []
    count = 0
    for pivots in combinations((1 << j for j in range(7)), 3):
        # Each generator has one leading pivot and zeros at the other pivots.
        free = [i for i in range(128) if not i & sum(pivots)]
        tails = [[i | p for i in free if i < p] for p in pivots]
        for a, b, c in product(*tails):
            offsets = (0, a, b, a ^ b, c, c ^ a, c ^ b, c ^ a ^ b)
            for origin in free:
                count += 1
                cube = tuple(
                    (v << 1) | (v.bit_count() % 2)
                    for v in (origin ^ offset for offset in offsets)
                )
                # Pivot order guarantees increasing integer order.
                masks = [
                    ranges[(cube[i], cube[j], cube[k], cube[l])]
                    for i, j, k, l in planes
                ]
                for omitted in range(8):
                    hit = 0
                    for q, mask in zip(planes, masks, strict=True):
                        if omitted not in q:
                            hit |= mask
                    if hit == goal:
                        winners.append(cube[:omitted] + cube[omitted + 1 :])
    assert count == 188976
    return sorted(winners), count * 8


def balanced_test(exact, full, by_quartet, target):
    """Demand two E and two Z per site. Find the exception and prove why."""
    special = 0b01001111
    classes = defaultdict(list)
    for w, signs in full.items():
        for s in signs:
            classes[s ^ exact[w][0]].append(w)
    assert set(classes) == {0, 75, 81, 85, 89, 109, 123}
    ways = [
        (a, b, c, d)
        for a, b, c, d in combinations_with_replacement(sorted(classes), 4)
        if a ^ b ^ c ^ d == special
    ]
    assert ways == [(0, 75, 81, 85), (0, 89, 109, 123)]
    for first, group in enumerate(ways):
        assert all(w >> 7 == first for delta in group[1:] for w in classes[delta])

    # With even E counts, a column is split two and two exactly when
    # neither all ones nor all zeroes occupy that column.
    balanced = {}
    unanimous = Counter()
    only_first = []
    for (a, b, c, d), masks in by_quartet.items():
        same = (a & b & c & d) | (255 ^ (a | b | c | d))
        if not same:
            balanced[a, b, c, d] = masks
        if special in masks:
            assert same & 128
            unanimous[a >> 7] += 1
            if same == 128:
                only_first.append((a, b, c, d))
    assert len(balanced) == 8736 and set().union(*balanced.values()) == target - {
        special
    }
    assert unanimous == {0: 16, 1: 200} and len(only_first) == 40

    # Show a split in every column whenever it is possible. The example
    # with agreement at site 1 can also realize other outcomes.
    shown = {}
    for q in [(20, 86, 169, 235), only_first[0], *balanced]:
        for signs in product(*(full[w] for w in q)):
            a, b, c, d = signs
            mask = bits(a ^ b ^ c ^ d)
            if q not in balanced and mask != bits(special):
                continue
            shown.setdefault(
                mask,
                [
                    [word(w), bits(s).translate(str.maketrans("01", "+-"))]
                    for w, s in zip(q, signs, strict=True)
                ],
            )
        if len(shown) == 32:
            break
    assert set(shown) == {bits(v) for v in target}
    for outcome, rows in shown.items():
        counts = [col.count("E") for col in zip(*(w for w, _ in rows), strict=True)]
        assert counts == ([4] + [2] * 7 if outcome == bits(special) else [2] * 8)
    return {
        "balanced_quartets": len(balanced),
        "balanced_outcomes": len(target) - 1,
        "exception": bits(special),
        "unanimous_at_first": {"E": unanimous[1], "Z": unanimous[0]},
        "only_first_unanimous": len(only_first),
        "difference_classes": {
            bits(d): list(map(word, sorted(group)))
            for d, group in sorted(classes.items())
            if d
        },
        "decompositions": [list(map(bits, group)) for group in ways],
        "witnesses": dict(sorted(shown.items())),
    }


def verify(folder):
    exact = solutions(folder / "exact")
    full = solutions(folder / "full")
    assert sum(map(len, exact.values())) == 128 and sum(map(len, full.values())) == 161
    assert all(exact[w][0] in full[w] for w in exact)
    # Site 1 is fixed, 2 equals 8, and 3,4,7,8 have even sum.
    target = {
        v
        for v in range(128)
        if (v & 65).bit_count() % 2 == 0 and (v & 51).bit_count() % 2 == 0
    }
    assert len(target) == 32
    assert all((s ^ exact[w][0]) in target for w, signs in full.items() for s in signs)
    by_quartet = {}
    histogram = Counter()
    for q in quartets(full):
        assert outcomes(exact, q) == {0}
        masks = Counter(a ^ b ^ c ^ d for a, b, c, d in product(*(full[w] for w in q)))
        histogram.update(masks)
        by_quartet[q] = frozenset(masks)
    assert len(by_quartet) == 85344 and set(histogram) == target
    assert pair_count(exact) == {0: 85344}
    assert pair_count(full) == histogram
    assert sum(histogram.values()) == 212391 and histogram[0] == 94647
    families = defaultdict(list)
    for q, mask_set in by_quartet.items():
        families[mask_set].append(q)
    assert len(families) == 60
    assert max(map(len, families)) == 24
    assert max(len(x | y) for x, y in combinations(families, 2)) == 28
    triples = [
        (x, y, z) for x, y, z in combinations(families, 3) if x | y | z == target
    ]
    assert len(triples) == 1
    plans = list(product(*(families[m] for m in triples[0])))
    assert len(plans) == 480
    assert min(len(set().union(*plan)) for plan in plans) == 8
    winners = covering_sets(by_quartet, target)
    assert len(winners) == 7 and all(len(s) == 7 for s in winners)
    second, tested = punctured_cubes(by_quartet, target)
    assert winners == second
    assert SAMPLE in winners
    catalog = []
    for support in winners:
        qs = list(quartets(support))
        assert len(qs) == 7
        n = next(
            i
            for i in range(4, 8)
            if any(
                set().union(*(by_quartet[q] for q in plan)) == target
                for plan in combinations(qs, i)
            )
        )
        catalog.append({"reports": list(map(word, support)), "fewest_quartets": n})
    assert Counter(item["fewest_quartets"] for item in catalog) == {4: 4, 5: 1, 6: 2}
    sample = next(
        plan
        for plan in combinations(quartets(SAMPLE), 4)
        if set().union(*(by_quartet[q] for q in plan)) == target
    )
    assert sorted(len(by_quartet[q]) for q in sample) == [8, 8, 16, 24]
    return {
        "report_quartets": len(by_quartet),
        "balance": balanced_test(exact, full, by_quartet, target),
        "sign_choices": sum(histogram.values()),
        "mask_counts": {bits(v): histogram[v] for v in sorted(target)},
        "quartets_by_range_size": dict(
            sorted(Counter(map(len, by_quartet.values())).items())
        ),
        "distinct_ranges": len(families),
        "best_coverage_by_quartet_count": [24, 28, 32],
        "covering_triples": len(plans),
        "punctured_cubes": tested,
        "three_quartet_example": [
            list(map(word, q)) for q in min(plans, key=lambda t: len(set().union(*t)))
        ],
        "minimum_supports": catalog,
        "four_quartet_example": [list(map(word, q)) for q in sample],
        "first_signs": {
            word(w): [bits(s).translate(str.maketrans("01", "+-")) for s in full[w]]
            for w in SAMPLE
        },
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--examples", type=Path, default=BASE)
    print(json.dumps(verify(parser.parse_args().examples), indent=2))
