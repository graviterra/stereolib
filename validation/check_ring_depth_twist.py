"""Replay parallel-path lift counts from scalar jumps, including proper deletions.

Run with Python 3.10+ from any directory. Only the standard library and the
project's original overlap solver are needed. The inputs are synthetic.
"""

from __future__ import annotations

import json
import sys
from collections import Counter, defaultdict
from itertools import combinations, product
from math import prod
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
from ring_overlap import solve

FIXTURE = ROOT / "validation/fixtures/ring-support-c68.json"
Rows = dict[int, Counter[str]]
Table = Counter[tuple[str, ...]]


def paths(n: int, layers: int, twists: int, narrow: bool) -> list[list[int]]:
    """Twist the last path on the first 'twists' layers."""
    offset = 256 * 3 ** (2 * n * layers)
    result = []
    for i in range(n):
        m = (i + 1) % n
        path = []
        for h in range(layers):
            sign = -1 if i == n - 1 and h < twists else 1
            if narrow:
                # Interleave x_j, y_j, with a single common shift for all layers.
                e = [offset + 3 ** (2 * n * h + j) for j in range(2 * n)]
                x, y, following = 2 * i, 2 * i + 1, 2 * m
                path.append(e[x] + sign * (e[following] - e[y]))
                skip = (x, y, following)
            else:
                e = [7 ** (n * h + j) for j in range(n)]
                path.append(abs(e[i] + sign * e[m]))
                skip = (i, m)
            path.extend(w for j, w in enumerate(e) if j not in skip)
        result.append(path)
    return result


def depths(path: list[int]) -> Rows:
    """Group signed scalar sums by depth and word, counting both Z shoulders."""
    rows = defaultdict(Counter)
    for signs in product((-1, 0, 1), repeat=len(path)):
        d = sum(s * w for s, w in zip(signs, path))
        word = "".join("E" if s else "Z" for s in signs)
        rows[d][word] += 2 ** signs.count(0)
    return dict(rows)


def join(rows: list[Rows]) -> Table:
    table = Counter()
    if not rows:
        return Counter({(): 1})
    for d in set.intersection(*(set(row) for row in rows)):
        for cells in product(*(row[d].items() for row in rows)):
            table[tuple(word for word, _ in cells)] += prod(k for _, k in cells)
    return table


def check_family(n: int, layers: int, narrow: bool) -> dict:
    steps = (n - 1) * (2 if narrow else 1)
    source = paths(n, layers, 0, narrow)
    balanced = [depths(p) for p in source]
    lengths = []
    ranks = []
    comparisons = 0
    for twists in range(layers + 1):
        graph = paths(n, layers, twists, narrow)
        changes = [
            (i, j)
            for i in range(n)
            for j, w in enumerate(graph[i])
            if source[i][j] != w
        ]
        if changes != [(n - 1, h * steps) for h in range(twists)]:
            raise AssertionError("expected one changed weight per twisted layer")
        lengths.extend(w for path in graph for w in path)
        rows = [depths(p) for p in graph]
        if twists:
            for size in range(n):
                for subset in combinations(range(n), size):
                    reference = join([balanced[i] for i in subset])
                    if join([rows[i] for i in subset]) != reference:
                        raise AssertionError((n, layers, narrow, twists, subset))
                    comparisons += 1

        # A diagonal support gives the rank by flattening along any one path.
        expected = {}
        for free in product("EZ", repeat=layers - twists):
            letters = ("Z",) * twists + free
            word = "".join(letter * steps for letter in letters)
            expected[(word,) * n] = 2 ** (
                letters.count("E") + n * steps * letters.count("Z")
            )
        actual = join(rows)
        if actual != expected:
            raise AssertionError((n, layers, narrow, twists, "full support or counts"))
        ranks.append(len(actual))

    if min(lengths) <= 0 or (narrow and 100 * max(lengths) >= 101 * min(lengths)):
        raise AssertionError("invalid jump range")
    return {
        "paths": n,
        "layers": layers,
        "narrow": narrow,
        "proper_table_comparisons_including_empty": comparisons,
        "ranks_by_number_of_twisted_layers": ranks,
    }


def graph_replay() -> int:
    """Compare every surviving E/Z assignment on all 64 subgraphs for n=3."""
    edges = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)]
    graphs = [paths(3, 1, t, False) for t in (0, 1)]
    weights = [[w for path in graph for w in path] for graph in graphs]
    rows = [depths(p) for p in graphs[0]]
    reference = {
        subset: join([rows[i] for i in subset])
        for size in range(3)
        for subset in combinations(range(3), size)
    }
    cases = 0
    for letters in product("EZ-", repeat=6):
        counts = []
        for jumps in weights:
            cores = [
                (u, v, w, c) for (u, v), w, c in zip(edges, jumps, letters) if c != "-"
            ]
            counts.append(solve(5, cores)["lifts"])
        if "-" in letters:
            words = ["".join(letters[k : k + 2]) for k in range(0, 6, 2)]
            intact = tuple(i for i, word in enumerate(words) if "-" not in word)
            dangling = sum(word.count("-") == 1 for word in words)
            lifts = reference[intact][tuple(words[i] for i in intact)] * 2**dangling
            if counts != [lifts, lifts]:
                raise AssertionError((letters, counts))
        else:
            expected = {"EEEEEE": [2, 0], "ZZZZZZ": [64, 64]}
            if counts != expected.get("".join(letters), [0, 0]):
                raise AssertionError((letters, counts))
        cases += 1
    return cases


def fixture_replay() -> dict:
    fixture = json.loads(FIXTURE.read_text(encoding="utf-8"))
    edges = [(0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 5), (5, 6), (6, 1)]
    if [(u, v) for u, v, _, _ in fixture["cores"]] != edges:
        raise AssertionError("unexpected path ordering")
    jumps = [w for _, _, w, _ in fixture["cores"]]
    rows = [depths(p) for p in (jumps[:2], jumps[2:4], jumps[4:])]
    if rows[0].keys() & rows[1].keys() != {0}:
        raise AssertionError("expected only depth zero to survive")
    table = join(rows)
    # Compare the complete sparse tensor against the outer product at zero.
    outer = {
        words: prod(row[0][word] for row, word in zip(rows, words))
        for words in product(*(row[0] for row in rows))
    }
    if table != outer or len(table) != 16 or sum(table.values()) != 1440:
        raise AssertionError("incorrect factorization or counts")
    if solve(**fixture)["lifts"] != 1440:
        raise AssertionError("overlap solver disagrees")
    all_e = ("EE", "EE", "EEEE")
    pair_depths = []
    for i, j in combinations(range(3), 2):
        common = rows[i].keys() & rows[j].keys()
        pair_depths.append(
            sorted(
                {
                    abs(d)
                    for d in common
                    if all_e[i] in rows[i][d] and all_e[j] in rows[j][d]
                }
            )
        )
    if all_e in table or pair_depths != [[0], [256], [260]]:
        raise AssertionError("incorrect all-E obstruction")
    return {
        "words": len(table),
        "lifts": sum(table.values()),
        "rank": 1,
        "all_E_absolute_depths_in_units_of_0.02_angstrom_AB_AC_BC": pair_depths,
    }


def main() -> None:
    cases = [(3, 1), (4, 1), (5, 1), (3, 2)]
    families = [
        check_family(n, h, narrow) for n, h in cases for narrow in (False, True)
    ]
    families.append(check_family(3, 4, False))
    report = {
        "fixture": fixture_replay(),
        "subgraph_word_pairs": graph_replay(),
        "families": families,
    }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
