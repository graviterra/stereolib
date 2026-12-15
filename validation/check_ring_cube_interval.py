"""Pin the cube rows and bracket the exact pucker transition by integer roots."""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from ring_cube_interval import cluster, domain, query, scene


def inventory(data: dict, n: int, pucker: bool) -> None:
    """Independent row list in the order of UniversalGuardScene.scene."""
    if (
        data["sites"] != list("BCXYUVAD")
        or data["parameters"] != [["V", "A"]]
        or data["readouts"]
    ):
        raise AssertionError("wrong sites, parameter or readouts")
    unit = {"lower": "1", "upper": "1"}
    zero = {"lower": "0", "upper": "0"}
    entries = [
        ("BX", unit),
        ("CX", unit),
        ("UX", unit),
        ("BXC", zero),
        ("BXU", zero),
        ("CXU", zero),
        ("BY", unit),
        ("CY", unit),
        ("VY", unit),
        ("BYC", zero),
        ("BYV", zero),
        ("CYV", zero),
        ("UA", unit),
        ("VA", {"lower": "0", "openLeft": True}),
        ("UAV", {"lower": f"-1/{n}", "upper": f"-1/{n}"}),
        ("XBY", {"lower": "0", "upper": "1/50", "openLeft": True, "openRight": True}),
        ("BA", unit),
        ("CD", unit),
        ("UD", unit),
        ("VD", unit),
        ("XBCU", "negative"),
        ("YBCV", "positive"),
    ]
    names = {2: "bond", 3: "bend", 4: "hand"}
    expected = [[names[len(s)], *s, arg] for s, arg in entries]
    if pucker:
        expected[15] = ["nonbond", "X", "Y", {"lower": "1"}]
    if data["constraints"] != expected:
        raise AssertionError("incorrect cube rows")
    edges = [set(row[1:3]) for row in expected if row[0] == "bond"]
    degrees = Counter(i for e in edges for i in e)
    if (
        len(edges) != 12
        or set(degrees.values()) != {3}
        or sum(a.isdisjoint(b) for a, b in combinations(edges, 2)) != 42
    ):
        raise AssertionError("unexpected cube graph")


def mutations() -> None:
    for pucker in (False, True):
        for i in range(22):
            data = scene(1000, pucker=pucker)
            rows = data["constraints"]
            if i == 15:
                rows[i][-1]["openLeft"] = pucker
            elif rows[i][0] == "bend":
                rows[i][-1]["openRight"] = True
            elif rows[i][0] == "hand":
                rows[i] = rows[41 - i]
            else:
                rows[i][1] = rows[i][2]
            try:
                inventory(data, 1000, pucker)
            except AssertionError:
                continue
            raise AssertionError(("accepted a corrupted row", i, pucker))


def bracket(n: int) -> int:
    """The adjacent decimal rationals are each within 10⁻⁶⁰ of the root."""
    low, high = domain(n)
    if (low, high) != (F(5 * n - 6, 5 * n), F(5 * n - 4, 5 * n)):
        raise AssertionError("wrong allowed interval")
    scale = 10**60
    t = (isqrt((n * n + 1) * scale**2) - scale) // n
    a, b = F(t, scale), F(t + 1, scale)
    if not (low < a < b < high and (n * a + 1) ** 2 < n * n + 1 < (n * b + 1) ** 2):
        raise AssertionError("invalid rational bracket")
    cases = [
        (low, a, [-1]),
        (a, a, [-1]),
        (a, b, [-1, 0, 1]),
        (b, b, [1]),
        (b, high, [1]),
        (low, high, [-1, 0, 1]),
    ]
    for lo, hi, signs in cases:
        result = query(n, lo, hi)
        if (
            result["pucker_signs"] != signs
            or result["crosses"] != (0 in signs)
            or result["strict_robust"] != (0 not in signs)
            or result["threshold"] != f"(sqrt({n * n + 1})-1)/{n}"
        ):
            raise AssertionError(result)
    return len(cases)


RULE = {
    "indices": "0 <= i < words",
    "constraint_index": 14,
    "cosine_UAV": "-1/(n+i)",
    "probe": "(sqrt((n+i)^2+1)-1)/(n+i)",
    "fails_only": "i",
}


def check_cluster(n: int, words: int) -> None:
    """Isolate each irrational probe in its own rational interval."""
    template = cluster(n, words)
    inventory(template, n, False)
    block = template["cluster"]
    lo, hi = map(F, block["span"])
    if (
        (lo, hi) != (F(n - 1, n), F(5 * n - 4, 5 * n))
        or block["n"] != n
        or block["words"] != words
        or block["index_rule"] != RULE
        or block["minimum_universal_probes"] != words
        or block["rational_failures"] != []
    ):
        raise AssertionError("wrong cluster span or cardinality")
    index = block["index_rule"]["constraint_index"]
    if index != 14 or len(block["probes"]) != words:
        raise AssertionError("incorrect shared probe index")
    for i, probe in enumerate(block["probes"]):
        k = n + i
        if probe != {
            "word": i,
            "cosine_UAV": f"-1/{k}",
            "length": f"(sqrt({k * k + 1})-1)/{k}",
        }:
            raise AssertionError("incorrect exact probe")
        rows = template["constraints"].copy()
        rows[index] = [
            "bend",
            "U",
            "A",
            "V",
            {"lower": probe["cosine_UAV"], "upper": probe["cosine_UAV"]},
        ]
        if rows != scene(k)["constraints"]:
            raise AssertionError("a second constraint changed")
        # Open intervals (1-1/k, 1-1/(k+1)) are mutually disjoint.
        a, b = F(k - 1, k), F(k, k + 1)
        low, high = domain(k)
        if not (
            low <= lo <= a < b <= hi <= high
            and (k * a + 1) ** 2 < k * k + 1 < (k * b + 1) ** 2
            and isqrt(k * k + 1) == k
        ):
            raise AssertionError(("incorrect isolation or nesting", k))


def clusters() -> None:
    for n, words in ((20, 2), (1000, 2), (1000, 100), (10000, 1000)):
        check_cluster(n, words)
    large = cluster(10**100, 10**99)["cluster"]
    if (
        "probes" in large
        or large["index_rule"] != RULE
        or large["n"] != 10**100
        or large["words"] != 10**99
        or large["minimum_universal_probes"] != 10**99
    ):
        raise AssertionError("unbounded expansion or truncated cluster")
    for args in ((19, 2), (1000, 1), (1000, 0), (1000, 101), (1000, 2.0)):
        try:
            cluster(*args)
        except ValueError:
            continue
        raise AssertionError(("accepted invalid cluster", args))


def main() -> None:
    count = 0
    for n in (3, 4, 72, 73, 1000, 1001, 10**6, 10**30):
        for pucker in (False, True):
            inventory(scene(n, pucker=pucker), n, pucker)
        count += bracket(n)
    mutations()
    clusters()
    limit = sys.get_int_max_str_digits()
    if 0 < limit <= 10000:
        n = 10 ** (limit // 2)
        result = query(n, *domain(n))
        if not result["crosses"] or result["threshold"] != f"(sqrt({n}^2+1)-1)/{n}":
            raise AssertionError("large exact threshold lost")
        if cluster(n, 2)["cluster"]["probes"][0]["length"] != result["threshold"]:
            raise AssertionError("large cluster threshold lost")
    lo, hi = domain(1000)
    for args in (
        (2, F(2, 5), F(3, 5)),
        (1000, hi, lo),
        (1000, 0, lo),
        (1000, hi, 1),
        (1000, 0.999, hi),
    ):
        try:
            query(*args)
        except ValueError:
            continue
        raise AssertionError(("accepted bad input", args))
    print(
        f"Cube replay passed for {count} exact intervals and 44 corrupted rows. "
        "Root brackets have width 10⁻⁶⁰. Isolated 2, 100 and 1000 mandatory probes."
    )


if __name__ == "__main__":
    main()
