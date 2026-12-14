"""Exhaust seven-dimensional candidates for a shortest ten at excess three.

A full graph on 128 inputs with no affine half and no provable shortening
would disprove this exclusion strategy. Fail visibly and show that graph.
Use --jobs for optional parallelism. No node limits or cached inputs.
"""

import argparse
import hashlib
import json
from collections import Counter
from collections.abc import Callable, Iterable
from concurrent.futures import ProcessPoolExecutor
from typing import TypeVar

from check_ring_ten_type_one import Rows, minimum_ten, reduced_lifts
from ring_ten_seven_layers import ANCHORS, bases, candidates, layers, rebases
from ring_ten_seven_pairs import joined

T = TypeVar("T")
X = range(128)
HALVES = tuple(
    tuple(x for x in X if (x & a).bit_count() % 2 == b)
    for a in range(1, 128)
    for b in range(2)
)


def affine_half(rows: Rows) -> bool:
    """Check the affine rank of the graph over each input hyperplane.

    A half spans six input directions, so rank seven with the affine
    bit appended is exactly the assertion that the gauges are affine
    there. An eighth pivot proves failure on the current half.
    """
    if len(rows) != 128 or rows[:10] != ANCHORS or len({v & 127 for v in rows}) != 128:
        raise AssertionError("Incomplete graph or misidentified anchors")
    table = [0] * 128
    for v in rows:
        table[v & 127] = v | 1024
    for half in HALVES:
        basis = {}
        for x in half:
            w = table[x]
            while w:
                k = w.bit_length()
                if k not in basis:
                    basis[k] = w
                    break
                w ^= basis[k]
            if len(basis) > 7:
                break
        else:
            if len(basis) != 7:
                raise AssertionError("The inputs alone have rank seven")
            return True
    return False


def complete(start: Rows) -> Counter[str]:
    """Adjoin all forced rows together. Otherwise branch on a smallest domain."""
    counts: Counter[str] = Counter()

    def visit(rows: Rows) -> None:
        counts["visits"] += 1
        extras = reduced_lifts(rows)
        if extras is None:
            counts["pair_rejections"] += 1
            return
        if len(rows) == 128:
            if affine_half(rows):
                counts["affine_half"] += 1
                return
            if not minimum_ten(extras):
                counts["shortened"] += 1
                return
            raise AssertionError(f"Unresolved seven-bit graph: {rows}")
        options = candidates(rows, extras)
        if options is None:
            counts["empty_domain"] += 1
            return
        forced = tuple(values[0] for values in options.values() if len(values) == 1)
        if forced:
            counts["propagations"] += 1
            visit(rows + forced)
            return
        if not minimum_ten(extras):
            counts["shortened"] += 1
            return
        counts["branches"] += 1
        for row in min(options.values(), key=len):
            visit((*rows, row))

    if len(start) != 80 or len({v & 127 for v in start}) != 80:
        raise AssertionError("Expected eighty distinct input words")
    visit(start)
    return counts


def assemble(base: Rows) -> tuple[Counter[str], list[Rows]]:
    choices = layers(base)
    counts = Counter(
        bases=1,
        rebases=sum(1 for _ in rebases(base)),
        layers=len(choices),
        unmarked=sum(not mask for _, mask in choices),
    )
    return counts, list(joined(base, choices, counts))


def run(
    pool: ProcessPoolExecutor | None,
    function: Callable[[Rows], T],
    rows: Iterable[Rows],
) -> Iterable[T]:
    return map(function, rows) if pool is None else pool.map(function, rows)


def census(pool: ProcessPoolExecutor | None) -> dict:
    stages: Counter[str] = Counter()
    remaining = []
    by_base = {}
    for index, (stats, charts) in enumerate(run(pool, assemble, bases())):
        stages.update(stats)
        remaining.extend(charts)
        if charts:
            by_base[index] = len(charts)
    digest = hashlib.sha256()
    for table in sorted(remaining):
        digest.update(b"".join(v.to_bytes(2, "little") for v in table))
    leaves: Counter[str] = Counter()
    for stats in run(pool, complete, remaining):
        leaves.update(stats)
    if not remaining or len(remaining) != stages["joined"] or not leaves["affine_half"]:
        raise AssertionError("Missing search stage")
    return {
        "assembly": dict(sorted(stages.items())),
        "tables_by_base": by_base,
        "tables_sha256": digest.hexdigest(),
        "completion": dict(sorted(leaves.items())),
        "unresolved": 0,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--jobs", type=int, default=1)
    jobs = parser.parse_args().jobs
    if jobs <= 0:
        parser.error("--jobs must be positive")
    if jobs == 1:
        report = census(None)
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            report = census(pool)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
