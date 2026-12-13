"""All 65,536 four-output supports with one forced-Z auxiliary site.

For four magnitude pairs, each absolute residual k is a possible fifth
Z magnitude. The alternative can always be chosen larger than their sum.
Keep the least attainable bound on the first four pairs' magnitudes for
integer arms. This costs the fifth site nothing in the minimization.
"""

import argparse
import json
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from pathlib import Path

from check_metric_supports import orbits


def masks(pairs):
    result = {}
    for i, (a, b, c, d) in enumerate(product(*reversed(pairs))):
        # One overall sign is immaterial. Try both relative signs inside
        # each half and both ways to combine their absolute contributions.
        for x in (a + b, a - b):
            for y in (c + d, c - d):
                for k in (abs(x + y), abs(x - y)):
                    result[k] = result.get(k, 0) | (1 << i)
    return result


def oriented(pairs, k, mask):
    for perm in permutations(pairs):
        for moved in product(*[(p, p[::-1]) for p in perm]):
            if masks(moved).get(k, 0) == mask:
                return moved
    raise RuntimeError("missing orientation")


def catalogue():
    reps = orbits(4)
    witnesses = {0: [(0, 0)] * 4 + [(2, 2)]}
    for bound in range(12):
        choices = [(z, e) for z in range(bound + 1) for e in range(z % 2, z + 1, 2)]
        for pairs in combinations_with_replacement(choices, 4):
            if pairs[-1][0] != bound:
                continue
            for k, value in masks(pairs).items():
                key = reps[value]
                if key not in witnesses:
                    main = oriented(pairs, k, key)
                    witnesses[key] = [*main, (k, sum(z for z, e in pairs) + 2)]
    assert set(witnesses) == set(reps) and len(witnesses) == 402
    return witnesses, reps


def verify(key, pairs, folder):
    # A second, direct test of all 32 possible full words.
    assert all((a + b) % 2 == 0 for a, b in pairs)
    counts = {}
    for v in product((0, 1), repeat=5):
        values = [p[i] for p, i in zip(pairs, v, strict=True)]
        count = sum(
            sum(x * s for x, s in zip(values, signs, strict=True)) == 0
            for signs in product((1, -1), repeat=5)
        )
        if count:
            counts["".join("ZE"[i] for i in v)] = count
    assert (
        sum(1 << sum((c == "E") << i for i, c in enumerate(w)) for w in counts) == key
    )
    if folder is not None:
        import render_polyene_closure
        from polyene_projection import report

        arms = [((a + b) // 2, (a - b) // 2) for a, b in pairs]
        drawing = render_polyene_closure.render(arms)
        assert report(drawing)["candidate_sign_counts"] == counts
        (folder / f"{key}.json").write_text(
            json.dumps(drawing, separators=(",", ":")) + "\n", encoding="ascii"
        )
    return len(counts), sum(counts.values())


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    parser.add_argument(
        "--drawings",
        action="store_true",
        help="render and check all representatives (requires --export and python-flint)",
    )
    args = parser.parse_args()
    if args.drawings and not args.export:
        parser.error("--drawings requires --export")
    witnesses, reps = catalogue()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        (args.export / "four-outputs.json").write_text(
            json.dumps(witnesses, sort_keys=True) + "\n", encoding="ascii"
        )
    folder = None
    if args.drawings:
        folder = args.export / "four-outputs"
        folder.mkdir(exist_ok=True)
    cost = {k: max(max(p) for p in pairs[:4]) for k, pairs in witnesses.items()}
    histogram = Counter(cost[k] for k in reps)
    checks = [verify(key, pairs, folder) for key, pairs in sorted(witnesses.items())]
    result = {
        "labeled": len(reps),
        "orbits": len(witnesses),
        "by_max_output_magnitude": [histogram[i] for i in range(12)],
        "maximal_cost_masks": sorted(k for k, v in cost.items() if v == 11),
        "representative_words": sum(v for v, _ in checks),
        "representative_signings": sum(v for _, v in checks),
    }
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
