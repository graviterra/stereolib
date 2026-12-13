"""Independent tests for ternary incidences and the loss of orientation.

For small inputs enumerate candidate subsets and two trit coefficients.
For fixed supports enumerate every local assignment on each side, divide out
the common rotations and, optionally, reflections. No molecular reader.
"""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from exact_cover import read_json, verify
from ternary_cover import analyze, minimum, population, problem


def _brute_covers(instance):
    table = instance["sets"]
    good = []
    for mask in range(1 << len(table)):
        selected = tuple(i for i in range(len(table)) if mask >> i & 1)
        if Counter(a for i in selected for a in table[i]) == Counter(
            instance["universe"]
        ):
            good.append(selected)
    return good


def _verify(instance, triples=False):
    p = problem(instance, triples)
    expected = _brute_covers(instance)
    for pins in ([], list(range(p.sites)), list(range(0, p.sites, 2))):
        result = analyze(p, pins)
        assert result["count"] == len(expected)
        assert (result["cover"] is None) == (not expected)
        if expected:
            assert tuple(result["cover"]) in expected
        if not pins:
            assert result["normalized_12"] == "0"
            assert result["first_12"] is None
        if len(pins) == p.sites:
            assert result["first_12"] == result["first_01"]
            assert (
                result["normalized_01"] == result["normalized_12"] == str(len(expected))
            )
        if result["first_12"] is not None:
            certificate = result["certificate_12"]
            assert len(certificate) == result["first_12"]
            assert sum(v for j, v in certificate if not j) % 3 == 1
            residual = Counter()
            linked = set(pins)
            for j, v in certificate:
                for i, w in p.rows[j].terms:
                    residual[i] += v * w
            assert all(c % 3 == 0 for c in residual.values())
            for _ in certificate:
                for j, _ in certificate:
                    active = {i for i, _ in p.rows[j].terms}
                    if linked & active:
                        linked.update(active)
            assert linked.intersection(i for i, _ in p.rows[0].terms)
        if result["first_01"] is not None:
            coeff = dict(result["minimum_certificate"])
            assert coeff[0] == 1 and len(coeff) == result["first_01"]
            residual = Counter()
            for j, v in coeff.items():
                for i, w in p.rows[j].terms:
                    residual[i] += v * w
            assert all(t % 3 == 0 for t in residual.values())
    if len(p.rows) <= 10:
        # Enumerate the dual independently, including solutions using a two.
        ways = Counter()
        for tail in product(range(3), repeat=len(p.rows) - 1):
            vec = (1, *tail)
            residual = [0] * p.sites
            for c, row in zip(vec, p.rows, strict=True):
                for t, v in row.terms:
                    residual[t] += c * v
            if all(a % 3 == 0 for a in residual):
                ways[len(vec) - vec.count(0)] += 1
        cost, _, counts, _ = minimum(p, set())
        assert cost == min(ways, default=None)
        assert sum(counts.values()) == ways[cost]
    return p


def _random():
    rng = Random(5103)
    for _ in range(500):
        n = rng.randrange(6)
        instance = {
            "universe": list(range(n)),
            "sets": [
                [a for a in range(n) if rng.getrandbits(1)]
                for _ in range(rng.randrange(8))
            ],
        }
        _verify(instance)
    for _ in range(60):
        triples = rng.sample(list(combinations(range(6), 3)), rng.randrange(7))
        _verify({"universe": list(range(6)), "sets": [list(t) for t in triples]}, True)
    print(
        "500 general indexed families including empty and duplicate sets, 60 triple families."
    )


def _classes(table):
    parts = {}
    for word, n in table.items():
        support = tuple(i for i, c in enumerate(word) if c != "-")
        parts.setdefault(support, Counter())[tuple(int(word[i]) for i in support)] += n
    assert all(sum(data.values()) == 9 for data in parts.values())
    return parts


def _difference_hist(parts, classes):
    # Each used site occurs exactly twice on a six-row exact cover. Orbit
    # identifiers are pair differences, with no reference to the equations.
    source = []
    columns = {}
    for active in classes:
        source.append(tuple(parts[active].elements()))
        for j, i in enumerate(active):
            columns.setdefault(i, []).append((len(source) - 1, j))
    pairs = [columns[i] for i in sorted(columns)]
    assert all(len(p) == 2 for p in pairs)
    out = Counter()
    for rows in product(*source):
        out[tuple((rows[i][a] - rows[j][b]) % 3 for ((i, a), (j, b)) in pairs)] += 1
    return out, sorted(columns)


def _erase(hist, sites, pins):
    out = Counter()
    for label, count in hist.items():
        key = tuple(
            t if i in pins else int(t != 0) for t, i in zip(label, sites, strict=True)
        )
        out[key] += count
    return out


def _tv(a, b):
    n = sum(a.values())
    assert sum(b.values()) == n
    return Fraction(sum(abs(a[s] - b[s]) for s in set(a) | set(b)), 2 * n)


def incompatible(parts, r, k):
    # Intersect allowed translations directly, using bitsets of actual
    # trit shifts. The unobserved class order is immaterial for this test.
    masks = []
    for active, left in parts[0].items():
        shifts = set()
        for delta in product(range(3), repeat=len(active)):
            translated = Counter(
                {
                    tuple((a + b) % 3 for a, b in zip(row, delta, strict=True)): v
                    for row, v in left.items()
                }
            )
            if translated == parts[1][active]:
                shifts.add(delta)
            else:
                assert translated.keys().isdisjoint(parts[1][active].keys())
        mask = 0
        for j, g in enumerate(product(range(3), repeat=r)):
            if tuple(g[i] for i in active) in shifts:
                mask |= 1 << j
        masks.append((active, mask))
    feasible = (1 << (3**r)) - 1
    bad = []
    for j in range(1, k + 1):
        for subset in combinations(masks, j):
            common = feasible
            for _, m in subset:
                common &= m
            if not common:
                assert j == k
                bad.append(tuple(a for a, _ in subset))
    return bad


def check_tables(tables, spec, label):
    parts = [_classes(table) for table in tables]
    assert parts[0].keys() == parts[1].keys() == parts[2].keys()
    circuits = incompatible(parts, spec.sites, spec.threshold)
    assert len(circuits) == analyze(spec)["count"]
    if not circuits:
        return
    for c, classes in enumerate(circuits):
        readings = [_difference_hist(part, classes) for part in parts]
        sites = readings[0][1]
        assert all(sites == s for _, s in readings)
        assert all(len(h) == 3 ** (len(sites) - 1) for h, _ in readings)
        for keep in range(len(sites) + 1):
            pins = set(sites[:keep])
            x, y, z = (_erase(h, sites, pins) for h, _ in readings)
            t01, t12 = _tv(x, y), _tv(y, z)
            expect = Fraction(2, 3) ** (len(sites) - max(keep, 1))
            assert t01 == _tv(x, z) == expect
            assert t12 == (expect if keep else 0)
            if keep in {0, 1, 2, len(sites)}:
                print(
                    label,
                    "support",
                    c,
                    "active",
                    len(sites),
                    "pins",
                    keep,
                    "conditional TV",
                    t01,
                    t12,
                )


def groups():
    # A correlated pair of sign generators at three sites. The nonidentity
    # product flips the two remaining sites. Independent erasures differ.
    for group, truth in [
        (
            [(1, 1, 1), (-1, 1, 1), (1, -1, 1), (-1, -1, 1)],
            (Fraction(4, 9), Fraction(4, 9)),
        ),
        (
            [(1, 1, 1), (-1, -1, 1), (1, -1, -1), (-1, 1, -1)],
            (Fraction(5, 9), Fraction(1, 3)),
        ),
    ]:
        counts = [Counter() for _ in range(3)]
        for t in product(range(3), repeat=3):
            orbit = min(
                tuple(a * b % 3 for a, b in zip(t, g, strict=True)) for g in group
            )
            counts[sum(t) % 3][orbit] += 1
        assert (_tv(counts[0], counts[1]), _tv(counts[1], counts[2])) == truth
    print("Equal-rank sign controls verified.")


def _tuple_orbits(table, spec, rows, pinned):
    """Quotient tuples directly by their ordered values at each block."""
    parts = _classes(table)
    occurrences = [[] for _ in range(spec.sites)]
    inputs = []
    for d, j in enumerate(rows):
        active = tuple(i for i, _ in spec.rows[j].terms)
        dist = parts[active]
        assert len(set(dist.values())) == 1
        inputs.append(list(dist))
        for a, i in enumerate(active):
            occurrences[i].append((d, a))
    out = Counter()
    for taken in product(*inputs):
        key = []
        for i, slots in enumerate(occurrences):
            if len(slots) <= 1:
                continue
            j, t = slots[0]
            delta = tuple((taken[k][p] - taken[j][t]) % 3 for k, p in slots[1:])
            if i not in pinned:
                delta = min(delta, tuple((-c) % 3 for c in delta))
            key.append(delta)
        out[tuple(key)] += 1
    return out


def membership(tables, spec):
    for pin, w in [(5, "32/243"), (6, "64/729"), (7, "64/729"), (8, "0")]:
        a = analyze(spec, [pin])
        assert a["normalized_01"] == "160/729" and a["normalized_12"] == w
        assert a["first_12"] == (8 if pin == 8 else 6)
    # Repeating class 9 transmits the sign at site 8 even though its
    # two coefficients cancel. None of the exact covers uses this class.
    certificate = analyze(spec, [8])["certificate_12"]
    assert certificate[-2:] == ((9, 1), (9, 2))
    for k in (6, 7, 8):
        rows = [j for j, _ in certificate[:k]]
        measured = _tv(*(_tuple_orbits(t, spec, rows, {8}) for t in tables[1:]))
        assert (measured > 0) == (k == 8)
        print("Unusable candidate, conditional TV at", k, "draws", measured)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    _random()
    groups()
    for stem in ("yes", "late", "no", "multiple", "sizes", "empty", "membership"):
        instance = read_json(args.examples / f"{stem}.json")
        proof = read_json(args.examples / f"{stem}-proof.json")
        assert verify(instance, proof)
        p = _verify(instance, stem not in ("empty", "sizes", "membership"))
        full = analyze(p)
        assert full["count"] == proof["count"]
        assert Fraction(full["tv_01_at_threshold"]) == Fraction(
            factorial(p.threshold) * proof["count"], len(p.rows) ** p.threshold
        )
        print(
            stem,
            "classes",
            len(p.rows),
            "K",
            p.threshold,
            "first",
            full["first_01"],
            "covers",
            full["count"],
        )
        if stem in ("sizes", "no"):
            check_tables([population(p, t) for t in range(3)], p, stem)
        if stem == "membership":
            membership([population(p, t) for t in range(3)], p)
        if stem == "sizes":
            assert analyze(p, [])["normalized_01"] == "304/729"
            # Sites 5 and 6 are private to candidates 0 and 4 respectively.
            for i in (5, 6, 7):
                a = analyze(p, [i])
                print(
                    "private site",
                    i,
                    "normalized 01",
                    a["normalized_01"],
                    "12",
                    a["normalized_12"],
                )
                assert a["normalized_01"] == "304/729"
                assert a["normalized_12"] == ("64/729" if i != 5 else "32/243")


if __name__ == "__main__":
    main()
