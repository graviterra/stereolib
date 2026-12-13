"""Construct optimal pairs of indexed populations and verify their observation orders.

The table minimizes the number of equally weighted entries PER population for
a shortest parity certificate using exactly m different active masks. The
derivation of the lower bound is in branch-populations.tex. Only Python's
standard library is needed. --sdf-dir reads the independent chemical TSVs.
"""

import argparse
import csv
import sys
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import factorial
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_branch_law import compare


@cache
def plan(k, m, excess):
    """Split k vertices over m blocks. Each block has degree 1+e before expansion."""
    if m == 1:
        return k * 2 ** (k - 1 + excess), ((k, excess),)
    choices = []
    for t in range(1, k - m + 2):
        for e in range(excess + 1):
            cost, rest = plan(k - t, m - 1, excess - e)
            choices.append((t * 2 ** (t - 1 + e) + cost, ((t, e), *rest)))
    return min(choices)


def optimum(k, m):
    if not 1 <= m <= k or k < 3:
        raise ValueError("expected 3 <= k and 1 <= m <= k")
    if m == 1:
        return k * 2 ** (k - 2), ((k, -1),)
    if m == k:
        return 2 * k - 2, ((1, 0),) + ((1, 1),) * (k - 2) + ((1, 0),)
    return plan(k, m, m - 2)


def tree(blocks):
    """Use a Pruefer sequence, replacing each vertex by a path."""
    roots = []
    edges = []
    start = 0
    for size, _ in blocks:
        roots.append(start)
        edges.extend((i, i + 1) for i in range(start, start + size - 1))
        start += size
    if len(blocks) == 1:
        return edges
    if len(blocks) == start:
        return [(i, i + 1) for i in range(start - 1)]
    remaining = {i: 1 + e for i, (_, e) in enumerate(blocks)}
    for j, (_, excess) in enumerate(blocks):
        for _ in range(excess):
            leaf = min(i for i, d in remaining.items() if d == 1)
            edges.append((roots[leaf], roots[j]))
            del remaining[leaf]
            remaining[j] -= 1
    a, b = remaining.keys()
    edges.append((roots[a], roots[b]))
    return edges


def construct(k, m):
    cost, blocks = optimum(k, m)
    edges = tree(blocks)
    assert len(edges) == k - 1
    incident = [set() for _ in range(k)]
    for i, (a, b) in enumerate(edges):
        incident[a].add(i)
        incident[b].add(i)
    assert len({frozenset(row) for row in incident}) == k
    left, right = {}, {}
    active = set()
    start = 0
    for size, excess in blocks:
        group = incident[start : start + size]
        coords = sorted(set.union(*group))
        assert len(coords) == size + excess and tuple(coords) not in active
        active.add(tuple(coords))
        for state in product((0, 1), repeat=len(coords)):
            digits = dict(zip(coords, state, strict=True))
            word = "".join(str(digits.get(i, "-")) for i in range(k - 1))
            signs = [(-1) ** sum(digits[i] for i in star) for star in group]
            for weights, flip in ((left, False), (right, start + size == k)):
                count = (size + sum(signs)) // 2 - (signs[-1] if flip else 0)
                assert count >= 0
                if count:
                    weights[word] = count
        start += size
    assert sum(left.values()) == sum(right.values()) == cost
    return left, right


def verify_table():
    rows = []
    for k in range(3, 13):
        for m in range(1, k + 1):
            x, y = construct(k, m)
            result = compare(x, y)
            assert result["first_difference"] == k
            cert = result["certificate"]
            assert len({tuple(row["active"]) for row in cert}) == m
            cost, blocks = optimum(k, m)
            assert cost >= 2 * k - 2 and (cost == 2 * k - 2) == (m == k)
            rows.append(
                (
                    k,
                    m,
                    cost,
                    ",".join(str(t) for t, _ in blocks),
                    ",".join(str(e + 1) for _, e in blocks),
                )
            )
    print(len(rows), "optimal constructions checked")
    print(
        "k=11, minimum counts by number of carriers",
        [v for k, m, v, *_ in rows if k == 11],
    )
    return rows


def count_path(r):
    """Number of sequences of draws seeing every pattern, via occupancy DP."""
    # DPs distinguish the two singleton endpoints and r-1 two-state classes.
    counts = {(0, 0): 1}
    total = 2 * r
    rows = []
    for length in range(1, 10 * r + 1):
        nxt = Counter()
        for (a, b), v in counts.items():
            nxt[a, b] += v * (a + 2 * b)
            if a < 2:
                nxt[a + 1, b] += v * (2 - a)
            if b < r - 1:
                nxt[a, b + 1] += v * 2 * (r - 1 - b)
        counts = nxt
        assert sum(counts.values()) == total**length
        numerator = counts[2, r - 1]
        rows.append((length, numerator, total**length))
    assert rows[r][1] == factorial(r + 1) * 2 ** (r - 1) and rows[r - 1][1] == 0
    print(
        "First nonzero path TV",
        Fraction(rows[r][1], rows[r][2]),
        "half reached at",
        next(d for d, a, b in rows if 2 * a >= b),
    )
    return rows


def check_sdf(folder):
    def words(name):
        with (folder / f"{name}.tsv").open(encoding="ascii") as table:
            return [r["word"] for r in csv.DictReader(table, delimiter="\t")]

    for r in (4, 10):
        active = words(f"active{r}")
        assert active == ["".join(row) for row in product("01", repeat=r)]
        for pop in construct(r + 1, 1):
            assert set(pop) <= set(active)
    for pop, name in zip(construct(11, 11), ("APATH", "BPATH"), strict=True):
        assert Counter(words(name)) == pop
    print("Active assignments and 20-row population files match the chemical reader")


def write(folder, rows, tv):
    folder.mkdir(parents=True, exist_ok=True)
    for name, header, table in [
        ("minimum", "order carriers count vertices degrees", rows),
        ("coverage", "draws covering_sequences all_sequences", tv),
    ]:
        with (folder / f"{name}.tsv").open("w", newline="", encoding="ascii") as f:
            writer = csv.writer(f, delimiter="\t", lineterminator="\n")
            writer.writerow(header.split())
            writer.writerows(table)
    for k, m, prefix in [
        (5, 1, "single4"),
        (11, 1, "single10"),
        (11, 11, "path10"),
        (11, 4, "four10"),
    ]:
        for side, pop in zip("ab", construct(k, m), strict=True):
            (folder / f"{prefix}-{side}.txt").write_text(
                "".join(f"{word} {n}\n" for word, n in sorted(pop.items())),
                encoding="ascii",
            )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    parser.add_argument("--sdf-dir", type=Path)
    args = parser.parse_args()
    rows = verify_table()
    coverage = count_path(10)
    if args.sdf_dir:
        check_sdf(args.sdf_dir)
    if args.export:
        write(args.export, rows, coverage)
