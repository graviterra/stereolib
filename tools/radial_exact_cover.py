"""Compile indexed exact cover to selected pair counts on a single methylated ring.

A lag g denotes the exact carbon distance for outer methyls g marks apart.
The input to the geometric inverse consists only of the mark count and
the lag conditions. Indices of occupied marks are a witness, never inputs
to a measurement. All pairs are unordered and counted once.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, pairwise
from math import isqrt
from pathlib import Path

import exact_cover
from stereo_channel import pair_score


def coded_score(instance):
    """Zero iff the selected rows cover exactly on one identity-reflection record.

    The score is twice the sum of squared item residuals. With no candidates
    use a single dummy choice forced off. This variant needs the code promise.
    """
    k, rows = exact_cover.masks(instance)
    terms = {(i,): -row.bit_count() for i, row in enumerate(rows)}
    if not rows:
        terms[(0,)] = 1
    for i, j in combinations(range(len(rows)), 2):
        if overlap := rows[i] & rows[j]:
            terms[i, j] = 2 * overlap.bit_count()
    return pair_score(max(1, len(rows)), k, terms)


def ruler(n):
    """Erdos-Turan distinct positive differences, with n marks."""
    if n <= 2:
        return list(range(n))
    p = n | 1
    while any(p % f == 0 for f in range(3, isqrt(p) + 1, 2)):
        p += 2
    return [2 * p * i + (i * i) % p for i in range(n)]


def linear_incidence(instance):
    """Rows sharing two items are split. Each new bit copies or negates an old one.

    The first len(rows) choices remain in input order. Two consecutive
    copies u,v are linked by the exact-one equations u+h=h+v=1.
    """
    k, rows = exact_cover.masks(instance)
    sources = [(i, True) for i in range(len(rows))]
    if all((a & b).bit_count() <= 1 for a, b in combinations(rows, 2)):
        return k, rows, sources
    parts = [0] * len(rows)
    for i, row in enumerate(rows):
        items = iter(exact_cover._indices(row))
        first = next(items, None)
        if first is None:
            continue
        parts[i] = 1 << first
        last = i
        for item in items:
            parts[last] |= 1 << k
            parts.extend([3 << k, (1 << (k + 1)) | (1 << item)])
            sources.extend([(i, False), (i, True)])
            last = len(parts) - 1
            k += 2
    return k, parts, sources


def layout(instance, *, population=False):
    if population:
        k, rows, _ = linear_incidence(instance)
        offsets = ruler(len(rows))
    else:
        k, rows = exact_cover.masks(instance)
        offsets = list(range(len(rows)))
    t = max(1, k)
    b = 4 * t * (max(offsets, default=0) + 1)
    positions = [3 * b + 4 * t * i for i in offsets]
    fixed = {4 * b - 1}
    for p, row in zip(positions, rows, strict=True):
        fixed.update(p + t + j for j in exact_cover._indices(row))
    return k, t, b, positions, fixed


def problem(instance, *, population=False):
    """The zero intervals are inclusive. All unlisted counts are free."""
    k, t, b, positions, fixed = layout(instance, population=population)
    lags = sorted([*positions, *fixed])
    zero = [
        [b + 1, 3 * b - 1],
        [4 * b, 8 * b],
        [9 * b + 1, 12 * b - 1],
        [12 * b + 1, 18 * b + 1],
    ]
    zero.extend([i + 1, j - 1] for i, j in pairwise(lags) if i + 1 < j)
    if lags[0] > 3 * b:
        zero.append([3 * b, lags[0] - 1])
    once = {12 * b, *fixed, *range(t, t + k)}
    if population:
        _, rows, _ = linear_incidence(instance)
        once.update(
            positions[j] - positions[i]
            for i, j in combinations(range(len(rows)), 2)
            if rows[i] & rows[j]
        )
    return {
        "marks": 36 * b + 2,
        "once": sorted(once),
        "zero_runs": sorted(zero),
    }


def positions_for(instance, cover, *, population=False):
    exact_cover.verify(instance, {"cover": cover})
    _, _, b, positions, fixed = layout(instance, population=population)
    if population:
        _, _, sources = linear_incidence(instance)
        original = set(cover)
        cover = [
            i
            for i, (source, sign) in enumerate(sources)
            if (source in original) == sign
        ]
    return sorted([0, 12 * b, *fixed, *(positions[i] for i in cover)])


def matches(panel, outer):
    """Evaluate only the observed histogram. No use of the incidence matrix."""
    from bisect import bisect_right

    m = panel["marks"]
    if (
        not isinstance(outer, list)
        or any(type(i) is not int or not 0 <= i < m for i in outer)
        or len(set(outer)) != len(outer)
    ):
        raise ValueError("expected distinct mark indices in range")
    runs = sorted(panel["zero_runs"])
    if any(a > b for a, b in runs) or any(b >= c for (_, b), (c, _) in pairwise(runs)):
        raise ValueError("expected disjoint intervals in panel")
    starts = [a for a, _ in runs]
    seen = Counter()
    for i, j in combinations(sorted(outer), 2):
        gap = min(j - i, m - (j - i))
        r = bisect_right(starts, gap) - 1
        if r >= 0 and gap <= runs[r][1]:
            return False
        seen[gap] += 1
    return all(seen[g] == 1 for g in panel["once"])


def decode(instance, outer, *, population=False):
    """Orient the unique long pair and recover the original indexed choices."""
    panel = problem(instance, population=population)
    if not matches(panel, outer):
        raise ValueError("outer positions violate the pair data")
    m = panel["marks"]
    _, _, b, positions, _ = layout(instance, population=population)
    support = set(outer)
    a = next(i for i in outer if (i + 12 * b) % m in support)
    normalized = {(i - a) % m for i in outer}
    if 4 * b - 1 not in normalized:
        normalized = {12 * b - i for i in normalized}
    result = [
        i for i, p in enumerate(positions[: len(instance["sets"])]) if p in normalized
    ]
    if normalized != set(positions_for(instance, result, population=population)):
        raise ArithmeticError("unexpected support")
    return result


def solve(instance, *, population=False):
    """The count uses the preimage problem, not a generic polynomial solver."""
    proof = exact_cover.solve(instance)
    exact_cover.verify(instance, proof)
    c = proof["count"]
    outer = None
    if proof["cover"] is not None:
        outer = positions_for(instance, proof["cover"], population=population)
        if decode(instance, outer, population=population) != proof["cover"]:
            raise ArithmeticError("inverse mismatch")
    return {
        "measurements": problem(instance, population=population),
        "dihedral_classes": c,
        "absolute_classes": 2 * c,
        "outer_witness": outer,
        "exact_cover": proof,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument(
        "--population",
        action="store_true",
        help="zero/one counts that force every member of a matching population to be a cover",
    )
    options = parser.add_mutually_exclusive_group()
    options.add_argument(
        "--panel", action="store_true", help="emit only the pair conditions"
    )
    options.add_argument(
        "--coded-score",
        action="store_true",
        help="different model: weighted counts on one stereo_channel row with identity reflection only",
    )
    options.add_argument(
        "--decode", type=Path, help="read a JSON array of occupied outer positions"
    )
    args = parser.parse_args()
    if args.population and args.coded_score:
        parser.error(
            "--population uses raw counts and cannot be combined with --coded-score"
        )
    instance = exact_cover.read_cli_problem(args.instance)
    if args.panel:
        result = problem(instance, population=args.population)
    elif args.coded_score:
        result = coded_score(instance)
    elif args.decode:
        result = {
            "cover": decode(
                instance, exact_cover.read_json(args.decode), population=args.population
            )
        }
    else:
        result = solve(instance, population=args.population)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
