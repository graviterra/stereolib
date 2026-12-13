"""Exhaust syndromes, check nearest lifts and audit ambiguous read costs."""

import argparse
import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_word_repair import check_projection, coefficients, decoder, nearest, repair


def letter_word(positions, n):
    return "".join("ZE"[i in positions] for i in range(n))


def queries(k):
    """Optimize by exhausting actual query subsets on the six alternatives."""
    blocks = frozenset(range(6))
    subsets = [frozenset(c) for j in range(1, k + 1) for c in combinations(blocks, j)]

    @cache
    def depth(remaining):
        if len(remaining) == 1:
            return 0
        return 1 + min(
            max(depth(remaining - q), depth(remaining & q))
            for q in subsets
            if remaining - q and remaining & q
        )

    for size in range(3, 6):
        for panel in combinations(subsets, size):
            if len({tuple(j in q for q in panel) for j in blocks}) == 6:
                return [depth(blocks), size]
    raise AssertionError("no fixed panel found")


def verify(n, examples):
    columns, leaders = decoder(n)
    d = {23: 11, 24: 12, 31: 5}[n]
    assert set(leaders) == set(range(1 << d))
    coeffs = coefficients(n)
    if examples:
        view = json.loads(
            (examples / f"{n}-projection.json").read_text(encoding="ascii")
        )
        check_projection(view, n)
        view["xy"][0][0] += 1
        try:
            check_projection(view, n)
        except ValueError:
            pass
        else:
            raise AssertionError("unregistered projection accepted")
    counts = Counter()
    replays = 0
    for choices in leaders.values():
        weight = len(choices[0])
        counts[weight] += 1
        if weight == 4:
            assert n == 24 and len(choices) == 6
            assert sorted(x for block in choices for x in block) == list(range(n))
        else:
            assert len(choices) == 1
        report = letter_word(choices[0], n)
        result = repair(report)
        assert result["distance"] == weight
        assert result["unique"] == (weight != 4)
        assert [x["flip_sites"] for x in result["repairs"]] == choices
        for index, row in enumerate(result["repairs"]):
            word, signs = row["word"], row["signs"]
            assert word == "".join("ZE"[a != b] for a, b in signs)
            assert (
                tuple(
                    i
                    for i, (a, b) in enumerate(zip(word, report, strict=True))
                    if a != b
                )
                == row["flip_sites"]
            )
            assert all(s in (-1, 1) and t in (-1, 1) for s, t in signs)
            assert (
                sum(s * a + t * b for (s, t), (a, b) in zip(signs, coeffs, strict=True))
                == 0
            )
            assert nearest(word) == ((),)
            node = result["parity_vs_report"]
            depth = 0
            while "sites" in node:
                assert 1 <= len(node["sites"]) <= 2
                changed = sum(report[i] != word[i] for i in node["sites"]) % 2
                node = node["different" if changed else "same"]
                depth += 1
            assert node == {"repair_index": index} and depth <= (
                3 if weight == 4 else 0
            )
            replays += 1
    assert all(counts[i] == comb(n, i) for i in range(2 if n == 31 else 4))
    assert counts[4] == (1771 if n == 24 else 0)
    assert len(columns) == n
    return {
        "syndromes": len(leaders),
        "distances": dict(sorted(counts.items())),
        "signed_replays": replays,
    }


def main():
    if not __debug__:
        raise RuntimeError("enable assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--examples", type=Path, help="also check the three registered projection files"
    )
    args = parser.parse_args()
    results = {n: verify(n, args.examples) for n in (23, 24, 31)}
    word = letter_word([1, 4, 5, 6, 7, 9, 11, 18], 23)
    assert nearest(word) == ((0, 4, 18),)
    tied = nearest(word + "Z")
    assert len(tied) == 6 and tied[0] == (0, 4, 18, 23)
    costs = [queries(k) for k in (1, 2, 3)]
    assert costs == [[5, 5], [3, 4], [3, 3]]
    print(
        json.dumps(
            {
                "cases": results,
                "read_costs_adaptive_fixed": costs,
                "reported": word,
                "repairs_with_Z_appended": tied,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
