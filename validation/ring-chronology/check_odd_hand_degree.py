"""Exhaust the three-sign groups and check small odd-valued mirror invariants."""

import json
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from odd_hand_degree import odd_kernel, solve


def pullback(g, x):
    return tuple(x[abs(i) - 1] * (1 if i > 0 else -1) for i in g)


def closure(n, generators):
    elements = [tuple(range(1, n + 1))]
    seen = set(elements)
    for x in elements:
        for g in generators:
            y = pullback(g, x)
            if y not in seen:
                elements.append(y)
                seen.add(y)
    return frozenset(elements)


def lattice():
    """Adjoin every outside signed permutation to each subgroup found."""
    full = {
        tuple(i * s for i, s in zip(p, signs, strict=True))
        for p in permutations((1, 2, 3))
        for signs in product((-1, 1), repeat=3)
    }
    groups = [closure(3, [])]
    found = {groups[0]: []}
    for group in groups:
        for g in sorted(full - group):
            generators = [*found[group], list(g)]
            larger = closure(3, generators)
            if larger not in found:
                groups.append(larger)
                found[larger] = generators
    return found


def first_order(orbit, reflected, n):
    """Compare full projected distributions, independently of Walsh sums."""
    for degree in range(1, n + 1):
        for sites in combinations(range(n), degree):
            left = Counter(tuple(x[i] for i in sites) for x in orbit)
            right = Counter(tuple(x[i] for i in sites) for x in reflected)
            if left != right:
                return degree
    return None


def single_degree(group, sites, *, unit):
    for degree in range(1, len(sites) + 1):
        for subset in combinations(range(len(sites)), degree):
            if sum(sites[i] != "DB" for i in subset) % 2 == 0:
                continue
            terms = {tuple(sorted(g[i] for i in subset)) for g in group}
            images = {
                (frozenset(map(abs, t)), prod(1 if i > 0 else -1 for i in t))
                for t in terms
            }
            if len(images) != len({s for s, _ in images}):
                continue
            if len(images) % 2:
                return degree
            if unit:
                continue
            vals = {
                abs(sum(z * prod(x[i - 1] for i in s) for s, z in images))
                for x in product((-1, 1), repeat=len(sites))
            }
            if 0 not in vals and len({v & -v for v in vals}) == 1:
                return degree
    return None


def decode(word):
    return tuple(1 if c == "+" else -1 for c in word)


def verify(problem, group):
    """Check each witness on the whole cube, including its reported degree."""
    sites = problem["sites"]
    n = len(sites)
    result = solve(problem)
    assert result["order"] == len(group)
    assert result["single_orbit_degree"] == single_degree(group, sites, unit=False)
    assert result["unit_orbit_degree"] == single_degree(group, sites, unit=True)

    def mirror(x):
        return tuple(v if k == "DB" else -v for v, k in zip(x, sites, strict=True))

    obstruction = result["mirror_obstruction"]
    if obstruction:
        word, g = decode(obstruction["word"]), tuple(obstruction["element"])
        assert g in group and pullback(g, mirror(word)) == word
        assert result["odd_degree"] is result["maximum_first_order"] is None
        assert not result["coefficients"] and not result["orbit_values"]
        return result

    values = {}
    first = []
    for entry in result["orbit_values"]:
        x, v = decode(entry["word"]), entry["value"]
        assert type(v) is int and v % 2
        orbit = {pullback(g, x) for g in group}
        reflected = {mirror(y) for y in orbit}
        assert not (orbit & reflected or values.keys() & (orbit | reflected))
        first.append(first_order(orbit, reflected, n))
        values.update(dict.fromkeys(orbit, v))
        values.update(dict.fromkeys(reflected, -v))
    assert max(first) == result["maximum_first_order"]
    poly = {
        tuple(c["sites"]): Fraction(c["coefficient"]) for c in result["coefficients"]
    }
    assert len(poly) == len(result["coefficients"]) and all(poly.values())
    assert max(map(len, poly)) == result["odd_degree"] >= max(first)
    for x in product((-1, 1), repeat=n):
        assert sum(c * prod(x[i - 1] for i in s) for s, c in poly.items()) == values[x]
    return result


def exhaustive():
    groups = lattice()
    assert len(groups) == 98
    degrees = {}
    for group, gens in groups.items():
        result = verify({"sites": ["CH"] * 3, "generators": gens}, group)
        # The independent marginal lower bound and witness coincide here.
        assert result["maximum_first_order"] == result["odd_degree"]
        degrees[group] = result["odd_degree"]
    pairs = 0
    for g, h in product(groups, repeat=2):
        if h < g and (len(g) // len(h)) % 2:
            assert degrees[g] == degrees[h]
            pairs += 1
    assert pairs == 55
    assert Counter(degrees.values()) == {1: 33, 3: 9, None: 56}
    return {
        "groups": len(groups),
        "proper_odd_index_inclusions": pairs,
        "by_odd_degree": Counter(
            "impossible" if d is None else str(d) for d in degrees.values()
        ),
    }


def example(gens, sites, expected):
    data = {"sites": sites, "generators": gens}
    result = verify(data, closure(len(sites), gens))
    assert (
        result["maximum_first_order"],
        result["odd_degree"],
        result["unit_orbit_degree"],
    ) == expected
    return {"problem": data, "result": result}


def examples():
    five = example([[-1, 3, -2, 5, -4], [1, 4, 5, 2, 3]], ["CH"] * 5, (3, 3, None))
    assert {abs(v["value"]) for v in five["result"]["orbit_values"]} == {1}
    assert [c["coefficient"] for c in five["result"]["coefficients"]] == [
        "1/2",
        "1/2",
        "-1/2",
        "1/2",
    ]
    square = example(
        [[2, 3, 4, 1, 5, -6], [3, 2, 1, 4, -5, -6]], ["CH"] * 6, (3, 5, None)
    )
    mixed = example(
        [[-1, -3, -2, -4, -5], [-1, -2, -3, -5, -4]], ["CH"] + ["DB"] * 4, (3, 4, None)
    )
    # A high-order character or difference of two gives three unit
    # coefficients after scaling. No choice of three odd integers solves it.
    for test, high in (
        (square, lambda a, b, c, d, u, v: a * b * c * u * v),
        (mixed, lambda x, a, b, c, d: x * a * c * (b - d)),
    ):
        g = closure(len(test["problem"]["sites"]), test["problem"]["generators"])
        sums = []
        for v in test["result"]["orbit_values"]:
            orbit = {pullback(h, decode(v["word"])) for h in g}
            sums.append(abs(sum(high(*x) for x in orbit)))
        assert sorted(sums) == [0, 0, 4, 4, 4], sums
    return {"two_cubic_orbits": five, "square_gap": square, "mixed_gap": mixed}


def guards():
    scaled = example([[-1, 5, 3, -4, 2], [-1, -2, 4, 3, 5]], ["CH"] * 5, (3, 3, 5))
    assert scaled["result"]["single_orbit_degree"] == 3
    alt = example([[-1, 3, 2, -4, 5], [-1, -4, -5, 2, 3]], ["CH"] * 5, (3, 3, None))
    assert alt["result"]["single_orbit_degree"] == 3
    assert odd_kernel([[6, 2]], 2) == [-1, 3]
    assert odd_kernel([[1, 1, 0], [1, -1, 0]], 3) is None
    assert odd_kernel([[0, 0, 0], [2, 3, 1], [4, 6, 2]], 3) == [1, -1, 1]
    example([[-1, -2]], ["TB", "DB"], (2, 2, 2))
    example([], ["DB"], (None, None, None))
    example([], ["CH", "TC", "OH", "TB", "DB", "DB", "DB", "DB"], (1, 1, 1))
    for sites, gens, limit in (
        (["SP"], [], 1),
        (["CH"] * 9, [], 1),
        (["OH"], [[-1]], 1),
    ):
        try:
            solve({"sites": sites, "generators": gens}, limit)
        except ValueError:
            continue
        raise AssertionError("accepted invalid or oversized action")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions must be enabled")
    guards()
    print(json.dumps({"three_sites": exhaustive(), "examples": examples()}, indent=2))
