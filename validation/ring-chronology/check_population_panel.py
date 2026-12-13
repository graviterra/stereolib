"""Check population support, raw distance constraints, and finite table intersections."""

import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import finite_ring_relation as relation
import radial_exact_cover as radial
from check_stereo_channel import choices, cover_choices, words
from flexible_six import require


def distances(points, m):
    return Counter(min(abs(x - y), m - abs(x - y)) for x, y in combinations(points, 2))


def passes(panel, hist, size=1):
    return all(hist[g] == size for g in panel["once"]) and not any(
        a <= g <= b for a, b in panel["zero_runs"] for g in hist
    )


def misleading_pair(population):
    # No two edges of a triangle partition its vertices. All and none give
    # membership counts two and zero per vertex and hence a spurious mean.
    problem = {"universe": [0, 1, 2], "sets": [[0, 1], [1, 2], [0, 2]]}
    panel = radial.problem(problem, population=population)
    _, _, b, p, fixed = radial.layout(problem, population=population)
    base = [0, 12 * b, *fixed]
    a = distances(base, panel["marks"])
    z = distances(base + p, panel["marks"])
    require(not (passes(panel, a) or passes(panel, z)), "unexpected cover")
    require(passes(panel, a + z, 2) != population, "mean test")
    return {
        "marks": panel["marks"],
        "fails": [[g, a[g], z[g]] for g in panel["once"] if a[g] + z[g] != 2],
    }


def verify_panel(instance):
    k, rows, sources = radial.linear_incidence(instance)
    panel = radial.problem(instance, population=True)
    _, t, b, p, fixed = radial.layout(instance, population=True)
    require(
        all((a & c).bit_count() <= 1 for a, c in combinations(rows, 2)),
        "nonlinear rows",
    )
    require(
        len({j - i for i, j in combinations(p, 2)}) == len(p) * (len(p) - 1) // 2,
        "ruler",
    )
    target = Counter(range(k))
    passed = 0
    for sub in choices(len(p)):
        points = [0, 12 * b, *fixed, *(p[i] for i in sub)]
        hist = distances(points, panel["marks"])
        incidence = Counter(j for i in sub for j in range(k) if rows[i] >> j & 1)
        require(all(hist[t + j] == incidence[j] for j in range(k)), "item lag")
        require(
            all(hist[p[i]] == int(i in sub) for i in range(len(p))), "first moments"
        )
        for i, j in combinations(range(len(p)), 2):
            expected = (rows[i] & rows[j]).bit_count() + int(i in sub and j in sub)
            require(hist[p[j] - p[i]] == expected, "quadratic moment")
        require(passes(panel, hist) == (incidence == target), "panel support")
        if incidence == target:
            cov = radial.decode(instance, points, population=True)
            require(
                all(
                    ((i in cov) == s) == (l in sub) for l, (i, s) in enumerate(sources)
                ),
                "split rows",
            )
            passed += 1
    require(
        passed == sum(loss == 0 for _, loss in cover_choices(instance)), "lift count"
    )
    return 2 ** len(p), passed


def table_checks():
    bit_pairs = words(2)
    tables = [[bit_pairs[i] for i in ids] for ids in choices(4)]
    count = total = 0
    for left, right in product(tables, repeat=2):
        spec = {
            "width": 3,
            "constraints": [
                {"columns": [0, 1], "allowed": left},
                {"columns": [1, 2], "allowed": right},
            ],
        }
        good = [w for w in words(3) if w[:2] in left and w[1:] in right]
        solved = relation.solve(spec)
        require(solved["count"] == len(good), "common assignment")
        if good:
            require(solved["word"] in good, "bad word")
        count += 1
        total += len(good)
    for width, allowed, expected in [(0, [""], 1), (0, [], 0), (2, [""], 4)]:
        spec = {"width": width, "constraints": [{"columns": [], "allowed": allowed}]}
        require(relation.solve(spec)["count"] == expected, "empty scope")
    return {"overlapping_table_pairs": count, "words": total}


def triene():
    spec = {
        "width": 3,
        "constraints": [
            {"columns": [0, 1, 2], "allowed": ["000", "011", "101", "110"]}
        ],
    }
    case = relation.as_cover(spec)
    output = relation.compile_panel(spec)
    panel = output["measurements"]
    results = {}
    mix = Counter()
    for sub, cost in cover_choices(case):
        if cost:
            continue
        outer = radial.positions_for(case, list(sub), population=True)
        hist = distances(outer, panel["marks"])
        require(passes(panel, hist), "failed raw counts")
        word = relation.recover(spec, [(18 - x) % panel["marks"] for x in outer])
        require(word == "".join(str(hist[g]) for g in output["bit_lags"]), "bit lags")
        results[word] = outer
        mix += hist
    require(
        sorted(results) == spec["constraints"][0]["allowed"] and passes(panel, mix, 4),
        "mixture",
    )
    return {
        "bit_lags": output["bit_lags"],
        "marks": panel["marks"],
        "outer_positions": results,
    }


def main():
    small = [
        {"universe": [0, 1], "sets": [list(row) for row in rows]}
        for rows in product(list(choices(2)), repeat=2)
    ]
    small.extend(
        [
            {"universe": [], "sets": [[]] * 5},
            {"universe": [0, 1, 2], "sets": [[0, 1], [1, 2], [0, 2]]},
        ]
    )
    cases = [verify_panel(c) for c in small]
    for n in range(1, 101):
        offsets = radial.ruler(n)
        require(
            len({j - i for i, j in combinations(offsets, 2)}) == n * (n - 1) // 2,
            "Sidon",
        )
    print(
        json.dumps(
            {
                "misleading_mixture": [misleading_pair(v) for v in (False, True)],
                "incidence_cases": len(cases),
                "expanded_assignments": sum(a for a, _ in cases),
                "covers": sum(b for _, b in cases),
                "tables": table_checks(),
                "triene": triene(),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
