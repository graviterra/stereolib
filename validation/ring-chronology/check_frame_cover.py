"""Independent counts, reversal groups and class-conditioned trit statistics."""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import prod
from pathlib import Path
from random import Random

from check_ternary_cover import _brute_covers, _classes, _difference_hist, _erase, _tv

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from exact_cover import read_json, verify
from frame_cover import (
    analyze,
    conditional_tv,
    encode,
    first_distinction,
    library,
    shortest,
)
from ternary_cover import population


def span(generators):
    result = {0}
    for g in generators:
        result |= {x ^ g for x in result}
    return result


def masks(t):
    return range(1 << t)


def family(t):
    known = {frozenset({0}): ()}
    queue = list(known)
    for h in queue:
        for g in masks(t):
            if g in h:
                continue
            child = h.union(x ^ g for x in h)
            if child not in known:
                known[child] = (*known[h], g)
                queue.append(child)
    return known


def orthogonal(h, mask):
    return all((x & mask).bit_count() % 2 == 0 for x in h)


def group_checks():
    count = pairs = 0
    for t in range(6):
        groups = family(t)
        by_check = {}
        for h, generators in groups.items():
            count += 1
            odd = []
            dual = set()
            for s in masks(t):
                if orthogonal(h, s):
                    dual.add(s)
                if all(x & s != s for x in h):
                    odd.append(s.bit_count())
            by_check[h] = dual
            hit = shortest(t, generators)
            assert (hit is None) == (not odd)
            if odd:
                assert hit.cost == min(odd) and hit.count == odd.count(min(odd))
                assert sum(1 << i for i in hit.selected) in dual
        if t > 4:
            continue
        for a, b in combinations(groups, 2):
            pairs += 1
            for offset in (0, 1):
                diff = by_check[a] ^ by_check[b]
                allowed = [
                    s.bit_count() for s in diff if offset or not s.bit_count() % 2
                ]
                expected = min((2 * d + 6 * (d % 2) for d in allowed), default=None)
                k, cert = first_distinction(t, groups[a], groups[b], offset)
                assert k == expected
                if k is not None:
                    selected, side = cert
                    bit = sum(1 << i for i in selected)
                    assert bit in diff and bit in by_check[(a, b)[side]]
                    assert 2 * len(selected) + 6 * (len(selected) % 2) == k
    assert count == 465
    print(
        "All",
        count,
        "subspaces through five sites and",
        pairs,
        "pairs through four sites in both phase regimes.",
    )


def tri(x):
    return (0, 1, -1)[x % 3]


def base(tables, p):
    parts = [_classes(table) for table in tables]
    classes = [tuple(i for i, _ in row.terms) for row in p.rows]
    assert all(part.keys() == set(classes) for part in parts)
    hist = []
    for b, part in enumerate(parts):
        h, sites = _difference_hist(part, classes[:6])
        assert sites == list(range(7))
        assert len(h) == 3**6
        assert all((sum(x[3:]) - sum(x[:3])) % 3 == b for x in h)
        # Scaled sine of the item-a difference times six doubled cosines.
        moment = sum(
            n * tri(-x[0]) * prod(2 if not v else -1 for v in x[1:])
            for x, n in h.items()
        )
        assert moment == tri(b) * sum(h.values())
        for row in classes[6::2]:
            pairs = Counter()
            for (a, i), (c, j) in product(part[row].elements(), repeat=2):
                pairs[tri(a - c), tri(i - j)] += 1
            assert pairs == {(0, 0): 27, (1, -1): 27, (-1, 1): 27}
        hist.append(h)
    free = _tv(*(_erase(h, sites, set()) for h in hist[1:]))
    locked = _tv(*(_erase(h, sites, {0}) for h in hist[1:]))
    assert free == 0 and locked == Fraction(2, 3) ** 6
    return free, locked


def replay(examples, tables):
    t = 5
    free, locked = base(tables, library(t))
    observed = []
    for stem, order in (("same-yes", 12), ("same-no", 16)):
        instance = read_json(examples / f"{stem}.json")
        code = encode(instance)
        result = analyze(code)
        assert code.slots == t and result["first_12"] == order
        h = span(code.generators)
        observed.append(code.generators)
        earliest = None
        for d in range(1, t + 1):
            signal = Fraction()
            for sites in combinations(range(t), d):
                # Sum over the actual three equally probable pair differences.
                # Reversal at a is free exactly when a permitted group element
                # can reverse every nonzero pair. No dual-code calculation.
                for ds in product(range(3), repeat=d):
                    active = sum((1 << i) for i, v in zip(sites, ds, strict=True) if v)
                    signal += free if any(x & active == active for x in h) else locked
            signal /= 3**d
            if signal and earliest is None:
                earliest = 6 + 2 * d
                print(
                    stem,
                    "first filtered signal",
                    earliest,
                    "sum of conditional distances",
                    signal,
                )
            if 6 + 2 * d == result["threshold"]:
                assert signal / 16 ** (6 + 2 * d) == Fraction(
                    result["filtered_tv_12_at_threshold"]
                )
        assert earliest == order
    print("Same files, fixed-phase distinction", first_distinction(t, *observed))


def _base_counts(table):
    # Sum over all distinct six-row draws. For optional rows only a
    # and c need their raw target readings. The other five coordinates
    # can immediately forget the sign of their difference.
    data = _classes(table)
    lists = [data[s] for s in ((0, 3), (1, 3, 4), (2, 4), (0, 5), (1, 5, 6), (2, 6))]
    hist = {}
    for (a, u), (b, v, w), (c, x), (d, y), (e, z, h), (f, i) in product(*lists):
        flags = (u != v, w != x, y != z, h != i, b != e)
        key = (a, c, (d - a) % 3, (f - c) % 3)
        hist.setdefault(flags, Counter())[key] += 1
    return hist


def _words(sites):
    # Under even flips the optional differences retain the zero pattern
    # and, if fully nonzero, the product of the signed trits.
    for values in product(range(3), repeat=2 * len(sites)):
        a, c = [], []
        delta = []
        for j, pair in enumerate(sites):
            x, y = values[2 * j : 2 * j + 2]
            for arm, v in zip(pair, (x, y), strict=True):
                (a if arm == "L" else c).append(v)
            delta.append(
                tri((x if pair[0] == "R" else -x) - (y if pair[1] == "R" else -y))
            )
        yield a, c, (tuple(z == 0 for z in delta), prod(delta))


def _up_to_sign(word):
    return min(word, tuple(-i for i in word))


def mixed_cases(tables):
    # Count actual ordered choices. Cache identical completions.
    x, y = map(_base_counts, tables[1:])
    assert x.keys() == y.keys()
    for d in (1, 3):
        scores = []
        for m in range(d + 1):
            pairs = ["LR"] * m + ["LL" if i % 2 == 0 else "RR" for i in range(d - m)]
            endings = list(_words(pairs))
            cache = {}
            total = 0
            for flags in x:
                a_counts, b_counts = x[flags], y[flags]
                diff = Counter()
                for key in a_counts.keys() | b_counts.keys():
                    weight = a_counts[key] - b_counts[key]
                    if not weight:
                        continue
                    if key not in cache:
                        a, c, r, s = key
                        cache[key] = Counter(
                            (
                                _up_to_sign((tri(r), *(tri(v - a) for v in left))),
                                _up_to_sign((tri(s), *(tri(v - c) for v in right))),
                                symbol,
                            )
                            for left, right, symbol in endings
                        )
                    for orbit, n in cache[key].items():
                        diff[orbit] += weight * n
                total += sum(abs(k) for k in diff.values())
            score = Fraction(total, 2 * 3**8 * 9**d)
            assert score == conditional_tv(d, m), (d, m, score)
            scores.append(str(score))
        print(
            "Direct orbit counts for",
            d,
            "optional pairs, ordered by mixed count",
            *scores,
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    group_checks()
    rng = Random(12979)
    for _ in range(500):
        u = list(range(rng.randrange(8)))
        instance = {
            "universe": u,
            "sets": [
                [i for i in u if rng.getrandbits(1)] for _ in range(rng.randrange(9))
            ],
        }
        result = analyze(encode(instance))
        expected = _brute_covers(instance)
        assert result["count"] == len(expected)
        assert (result["cover"] is None) == (not expected)
        if expected:
            assert tuple(result["cover"]) in expected
    print("500 indexed families matched direct subset enumeration.")
    for name in (
        "yes",
        "no",
        "late",
        "multiple",
        "membership",
        "sizes",
        "empty",
        "same-yes",
        "same-no",
    ):
        data = read_json(args.examples / f"{name}.json")
        proof = read_json(args.examples / f"{name}-proof.json")
        assert verify(data, proof)
        result = analyze(encode(data))
        assert proof["count"] == result["count"]
        print(
            name,
            "slots",
            result["optional_sites"],
            "threshold",
            result["threshold"],
            "first 12",
            result["first_12"],
            "covers",
            result["count"],
        )
    p = library(5)
    tables = [population(p, b) for b in range(3)]
    replay(args.examples, tables)
    mixed_cases(tables)


if __name__ == "__main__":
    main()
