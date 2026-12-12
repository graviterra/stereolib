"""Exact witnesses for rational ring populations and comparison to explicit tensors."""

import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_orbit_law import compare, read_counts


def transform(word, sign, shift):
    return "".join(word[sign * (j - shift) % len(word)] for j in range(len(word)))


def explicit(counts, k):
    """Average over the whole group acting once on a tuple, retaining repeats."""
    table = Counter()
    n = len(next(iter(counts)))
    for step in (1, -1):
        for shift in range(n):
            pop = [(transform(w, step, shift), c) for w, c in counts.items()]
            for draws in product(pop, repeat=k):
                mass = 1
                for _, weight in draws:
                    mass *= weight
                table[tuple(w for w, _ in draws)] += mass
    return {t: Fraction(c, 2 * n * sum(counts.values()) ** k) for t, c in table.items()}


def small():
    rng = Random(3901)
    cases = []
    for n in range(1, 10):
        for _ in range(10):
            x = Counter()
            y = Counter()
            for i in range(3):
                word = "".join(rng.choices("EZ", k=n))
                x[word] += rng.randint(1, 4)
                y[transform(word, rng.choice([-1, 1]), rng.randrange(n))] += x[word]
            cases.append((x, y))
            cases.append((x, {transform(w, -1, n // 2): c * 5 for w, c in x.items()}))
    for x, y in cases:
        report = compare(x, y)
        if report["map"] is not None:
            g = report["map"]
            assert {transform(w, **g): c * sum(y.values()) for w, c in x.items()} == {
                w: c * sum(x.values()) for w, c in y.items()
            }
            continue
        order = report["first_difference"]
        assert order <= 4
        for k in range(1, order + 1):
            left, right = explicit(x, k), explicit(y, k)
            distance = sum(
                (left.get(w, 0) - right.get(w, 0)) ** 2
                for w in left.keys() | right.keys()
            )
            assert distance == (
                0 if k < order else Fraction(report["squared_tensor_distance"])
            )
    with TemporaryDirectory() as d:
        path = Path(d) / "counts.txt"
        path.write_text("E 1" + "0" * 5000 + "\nE 2\n", encoding="utf-8")
        assert read_counts(path) == {"E": 10**5000 + 2}
        for invalid in ("+5", "-2", "0", "0.5", "1e5", "NaN", "1_2", "1 1"):
            path.write_text("E " + invalid, encoding="utf-8")
            try:
                read_counts(path)
            except ValueError:
                continue
            raise AssertionError(invalid)
    large = 10**2300
    result = compare({"Z": large, "E": 1}, {"Z": large - 1, "E": 2})
    assert (
        result["first_difference"] == 1
        and len(result["squared_tensor_distance"]) > 4300
    )
    for bad in (
        {},
        {"": 1},
        {"Z": 1},
        {"ZZ": 0},
        {"ZE": -1},
        {"EE": True},
        {"EX": 1},
        {"ZE": 0.25},
    ):
        try:
            compare({"EZ": 1}, bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    print("Explicit tuple checks or matching maps for", len(cases), "population pairs")


def c6(i):
    return (2, 1, -1, -2, -1, 1)[i % 6]


def c25(i):
    return 25 * (i % 25 == 0) - 5 * (i % 5 == 0)


def c35(i):
    return (5 * (i % 5 == 0) - 1) * (7 * (i % 7 == 0) - 1)


def populations():
    def population(sign):
        return [
            17 + c6(j) + 2 * c6(j - 1) + c25(sign * j) + c35(sign * j - 1)
            for j in range(1050)
        ]

    return population(1), population(-1)


def one_e(counts):
    return {
        "Z" * j + "E" + "Z" * (len(counts) - 1 - j): mass
        for j, mass in enumerate(counts)
    }


def dot_powers(a, b):
    """Direct positional calculation, independent of bit rotations in the tool."""
    n = len(a)
    dots = [
        sum(c * b[(sign * j + shift) % n] for j, c in enumerate(a))
        for sign in (-1, 1)
        for shift in range(n)
    ]
    return [sum(x**k for x in dots) for k in range(1, 11)]


def lower_bound(export):
    x, y = populations()
    assert sum(x) == sum(y) == 17850 and min(x) == min(y) == 1
    xx, xy, yy = dot_powers(x, x), dot_powers(x, y), dot_powers(y, y)
    gaps = [a - 2 * b + c for a, b, c in zip(xx, xy, yy)]
    assert gaps == [0] * 9 + [3016349018887984475062500000000000000000000000]
    data = one_e(x), one_e(y)
    result = compare(*data)
    assert result["first_difference"] == 10
    assert Fraction(result["squared_tensor_distance"]) == Fraction(
        gaps[-1], 2100 * 17850**20
    )
    print("1050 one-E positions, 17850 settings per population. Integer gaps", gaps)
    if export:
        export.mkdir(parents=True, exist_ok=True)
        for name, pop in zip("ab", data):
            path = export / f"one-e-{name}.txt"
            path.write_text("".join(f"{word} {mass}\n" for word, mass in pop.items()))
            assert read_counts(path) == pop
        (export / "one-e-counts.tsv").write_text(
            "site\ta\tb\n"
            + "".join(f"{i}\t{a}\t{b}\n" for i, (a, b) in enumerate(zip(x, y)))
        )


def odd_example():
    # CRT factors of lengths 99 and 175. Each displacement is one independent
    # pair of offsets, with a *common* direction on the two cycles.
    def f(j):
        return (
            9 * (j % 9 == 0)
            - 3 * (j % 3 == 0)
            + (3 * (j % 3 == 1) - 1) * (11 * (j % 11 == 1) - 1)
        )

    def h(j):
        return c25(j) + c35(j - 1)

    def correlations(fn, n):
        values = [fn(i) for i in range(n)]
        assert sum(values) == 0
        return [
            [
                sum(value * values[(s * i + k) % n] for i, value in enumerate(values))
                for k in range(n)
            ]
            for s in (1, -1)
        ]

    left = correlations(f, 99)
    right = correlations(h, 175)
    assert min(f(j) for j in range(99)) + min(h(j) for j in range(175)) > -100
    # Self overlaps for both populations coincide as multisets. Reflection
    # of just the second component swaps its two direction lists in cross terms.
    terms = Counter()
    for s, t in product(range(2), repeat=2):
        for u, v in product(left[s], right[t]):
            terms[99 * 175 * 100**2 + 175 * u + 99 * v] += 2 if s == t else -2
    gaps = [sum(count * dot**k for dot, count in terms.items()) for k in range(1, 9)]
    assert gaps[:7] == [0] * 7 and gaps[-1] > 0
    print("Odd example (17325 sites). Integer gaps", gaps)


def check_units(bound):
    """Audit two-unit coverage and the exceptional triple construction."""
    from math import gcd

    for d in range(2, bound + 1):
        units = {i for i in range(d) if gcd(i, d) == 1}
        twice = {2 * i % d for i in range(d)}
        assert {(a - b) % d for a in units for b in units} == twice
        t = (d // (d & -d)) % d
        assert all((t - u) % d in twice for u in units)
        for x, y in product(sorted(twice), repeat=2):
            if any((u + x) % d in units and (u - y) % d in units for u in units):
                continue
            assert d % 3 == 0 and x % 3 == y % 3 != 0
            assert any(
                (a + x) % d in units
                and (b + y) % d in units
                and (t - a - b) % d in units
                and (t - a - b - x - y) % d in units
                for a in units
                for b in units
            )
    print("CRT checks through order", bound)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    small()
    for a, b in [((0, 3, 3), (1, 1, 4)), ((1, 5, 6, 0, 0), (7, 3, 0, 0, 2))]:
        left, right = ({w: c for w, c in one_e(row).items() if c} for row in (a, b))
        assert explicit(left, 2) == explicit(right, 2)
        assert explicit(left, 3) != explicit(right, 3)
        assert compare(left, right)["first_difference"] == 3
    check_units(120)
    odd_example()
    lower_bound(args.export)
