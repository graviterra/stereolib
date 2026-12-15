"""Independent bounded checks of the length graph and the six-digit test."""

import json
import sys
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_length_graph import classify


def require(value, case):
    if not value:
        raise AssertionError(case)


def graph_checks():
    # Merge equal partial vertex demands. A nonzero boundary rules out a
    # constant edge parity on a cycle, irrespective of the chosen lift.
    counts = Counter()
    moves = [(0, 0), (2, 0), (-2, 0), (0, 2), (0, -2), *product((-1, 1), repeat=2)]
    for n in range(2, 6):
        for m in (n - 1, n):
            for edges in combinations(combinations(range(n), 2), m):
                vertices = {0}
                for _ in range(n):
                    for a, b in edges:
                        if a in vertices or b in vertices:
                            vertices.update((a, b))
                if len(vertices) != n:
                    continue
                degrees = Counter(v for edge in edges for v in edge)
                tree = m < n
                if not tree and any(d != 2 for d in degrees.values()):
                    continue
                counts["trees" if tree else "cycles"] += 1
                possible = {(0,) * n}
                for a, b in edges:
                    nxt = set()
                    for vec in possible:
                        for u, v in moves:
                            w = list(vec)
                            w[a] += u
                            w[b] += v
                            nxt.add(tuple(w))
                    possible = nxt
                for demand in product(range(-2, 3), repeat=n):
                    odd = {i for i, d in enumerate(demand) if d % 2}
                    if odd and len(odd) % 2 == 0:
                        require(demand in possible, (edges, demand))
                        counts["demands"] += 1
    return dict(counts)


def raw(weights):
    # All possible values of S - 2u, obtained independently from signs.
    states = {
        (sum(word[:3]) - 2 * word[3], word[0] * word[1] * word[2])
        for word in product((-1, 1), repeat=4)
    }
    sums = {(0, 0)}
    for b in weights:
        sums = {
            (x + b * s, mask | (1 if p > 0 else 2))
            for x, mask in sums
            for s, p in states
        }
    return (0, 3) not in sums


def uniform_tests():
    tally = Counter()
    values = [a for a in range(-16, 17) if a]
    for k in (3, 4, 5):
        for weights in combinations_with_replacement(values, k):
            if sum(weights) or -weights[0] > weights[-1]:
                continue
            rows = [(a, -a, -a) for a in weights]
            result = classify(rows)
            require((result["result"] == "exact") == raw(weights), (weights, result))
            if result["result"] == "exact":
                require(result["hidden_rhs"] == [2 * a for a in weights], result)
            tally[result["result"]] += 1
    for radix, expected in ((4, "impossible"), (5, "exact"), (6, "exact")):
        bs = [radix**j for j in range(7 if radix == 4 else 128)]
        result = classify([(a,) * 3 for a in bs + [-sum(bs)]])
        require(result["result"] == expected, (radix, result))
    return dict(tally)


def families():
    scores = Counter({0: 1})
    case = []
    for i in range(1, 14):
        v = 100**i
        row = (v - 1, v, v + 2)
        case.append(row)
        local = [
            a * row[0] + b * row[1] + a * b * row[2]
            for a, b in product((-1, 1), repeat=2)
        ]
        updated = Counter()
        for x, m in scores.items():
            for y in local:
                updated[x + y] += m
        scores = updated
    pairs = sum(m * m for m in scores.values())
    require(
        (len(scores), pairs, sum(scores.values())) == (159745, 658194764920, 4**13),
        pairs,
    )
    record = classify(case, compress=True)
    require(
        record["positive_components"] == 1 and record["result"] == "impossible", record
    )
    mixed = classify(case + [(7, 9, 11)], constant=3, compress=True)
    require((0, 18) in mixed["edges"] and mixed["result"] == "impossible", mixed)

    def edge(a, b, i):
        return a + b, b - a, 10 ** (i + 20)

    outsider = classify(case + [(3, 12, 37), (7, 9, 11)], compress=True)
    require(
        outsider["positive_components"] == 2
        and outsider["reason"] == "one outside triple",
        outsider,
    )
    two = [edge(1 if i <= 4 else 10, 10**i, i) for i in range(2, 10)]
    zero_tree = [(10**14, 10**14, 10**15)]
    bare = classify(two)
    require(
        bare["reason"] == "two positive trees" and bare["result"] == "impossible", bare
    )
    answer = classify(two + zero_tree)
    require(
        answer["reason"] == "no short relation" and answer["positive_components"] == 2,
        answer,
    )
    cut = classify(
        [edge(1, 10**i, i) for i in range(2, 6)]
        + [edge(101, 10**i, i) for i in range(6, 10)]
        + zero_tree
    )
    require(cut["result"] == "impossible" and cut["roots"] == [2], cut)
    unresolved = classify(
        [edge(1, v, i) for i, v in enumerate((100, 200, 300, 400))]
        + [edge(10, v, i + 4) for i, v in enumerate((1000, 2000, 3000, 4000))]
        + zero_tree
    )
    require(
        unresolved["result"] == "undecided" and sum(unresolved["signed_zero"]) == 0,
        unresolved,
    )
    cycle = [edge(a, b, i) for i, (a, b) in enumerate(((1, 5), (5, 21), (1, 21)))]
    require(classify(two + cycle)["reason"] == "proper cycle", cycle)
    return {
        "thirteen": {"scores": len(scores), "pairs": pairs, "graph": record},
        "mixed": mixed,
        "outside": outsider,
        "bare_trees": bare,
        "two_trees_and_zero": answer,
        "one_root": cut,
        "short_zero": unresolved,
    }


def invalid_tests():
    for rows in (
        [],
        [(1, 2, 3)] * 2,
        [(1, 2)] * 3,
        [(True, 2, 3)] * 3,
        [(1, 2, 3.0)] * 3,
    ):
        try:
            classify(rows)
        except ValueError:
            continue
        raise AssertionError(rows)
    rows = [(a,) * 3 for a in (1, 5, -6)]
    require(classify(rows, constant=1)["result"] == "impossible", rows)
    require(classify(rows + [(1, 2, 0)])["result"] == "impossible", rows)


if __name__ == "__main__":
    invalid_tests()
    print(
        json.dumps(
            {"graphs": graph_checks(), "uniform": uniform_tests(), "cases": families()},
            indent=2,
            sort_keys=True,
        )
    )
