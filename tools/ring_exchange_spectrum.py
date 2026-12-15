"""Exact spectrum of optimal label counts at squared radius eight.

This is a corollary of the 72-carbon ideal audit. Run
ring_ideal_exchange_audit.py separately to check the geometric reduction
to CUT, LEVEL and SLOPE. Here first and second are 12-bit lift words,
delta is their XOR, and only nonconstant delta is considered.

On a CUT both incident lift states z must vanish. Call the remaining
vertices free. They lie in paths because there are at least two cuts.
Each permitted matrix entry is 8 * 2**(-z_i-z_j). The only further
exclusion is simultaneous ones on SLOPE edges with both endpoints free.
Keep just these edges on the free vertices, including isolated vertices.
Summing over z now counts independent sets with weight 1/4 per selected
vertex, times 8**12. For a path of n vertices let q(n) be its weighted
sum times 4**n. Splitting on the final vertex gives q(0)=1, q(1)=5 and
q(n)=4*(q(n-1)+q(n-2)). Thus a partition of f free vertices into
component sizes t has count 2**(36-2*f) times the product of q(t).

For a cycle of k >= 3 vertices with the same transfer law, replace 36
by 3*k. This statement assumes the matrices, with no claim about other
ring geometries. The recurrence gives q(n)=2**(n-1)*P(n+2), where P is
the Pell sequence 0,1,2,5,12,29,... . For n >= 1, P(n+2) has a prime
divisor absent from earlier positive Pell numbers. See Faye and Luca,
2017, p. 232, https://doi.org/10.2298/PIM1715231F . That divisor is
odd since P(2)=2. After removing factors for larger sizes, the odd part
of P(n+2) therefore divides the remaining count exactly as many times
as n occurs. The all-zero state path gives count >= 8**k, bounding the
largest size to try. Once the sizes are known, the exponent of 2 recovers
k itself. No prime factorization is required.

Two cuts touch at least three vertices, so f is at most nine. To realize
any partition with 0 <= f <= 9, give delta one run of f+2 equal bits.
Fill the remaining 10-f positions with an odd number of alternating
runs of length one or two. This is possible by choosing singletons and
merging two if the number of positions is even. The long run has f free
interior vertices. Make first change along exactly the edges inside
each desired component. No transition is prescribed outside the path.
Replacing 10 by k-2 and nine by k-3 proves the same construction for
every k. Thus each partition of 0 through k-3 gives one distinct count.

For multiplicities, fix delta and prescribe which of e consecutive free
edges have changes in first. The e edges form a forest, so each choice
has 2**(12-e) extensions to first. This program enumerates one extension
per choice, checks its count against the cyclic transfer product, and
checks that different size partitions always give different counts for
this ring. Each unordered pair of distinct classes up to global sign
reversal has eight ordered word representatives with the same count.
"""

import json
from collections import Counter
from collections.abc import Iterator
from fractions import Fraction
from functools import cache
from itertools import product
from math import prod

if __package__:
    from .ring_ideal_exchange_audit import check, count_eight
else:
    from ring_ideal_exchange_audit import check, count_eight

SIZE = 12
WORDS = 1 << SIZE


@cache
def path_weight(n: int) -> int:
    if n < 2:
        return (1, 5)[n]
    return 4 * (path_weight(n - 1) + path_weight(n - 2))


def decode(count: int) -> tuple[int, tuple[int, ...]]:
    """Recover cycle size and component sizes, rejecting unattainable counts."""
    check(count >= 8**3, "count too small for a nonconstant cycle")
    bound = (count.bit_length() - 1) // 3 - 3
    # At the start of the descending loop these are P(bound+1), P(bound+2).
    prev, pell = 1, 2
    for _ in range(bound):
        prev, pell = pell, 2 * pell + prev
    twos = count & -count
    exponent = twos.bit_length() - 1
    residual = count // twos
    sizes = []
    for n in range(bound, 0, -1):
        power = pell & -pell
        divisor = pell // power
        check(divisor > 1, "missing odd Pell divisor")
        while residual % divisor == 0:
            residual //= divisor
            sizes.append(n)
            exponent += n + 1 - (power.bit_length() - 1)
        prev, pell = pell - 2 * prev, prev
    k, remainder = divmod(exponent, 3)
    check(
        residual == 1 and remainder == 0 and sum(sizes) <= k - 3,
        "count has no nonconstant transfer cycle",
    )
    return k, tuple(reversed(sizes))


def partitions(n: int, least: int = 1) -> Iterator[tuple[int, ...]]:
    if n == 0:
        yield ()
    for head in range(least, n + 1):
        for tail in partitions(n - head, head):
            yield (head, *tail)


def free_runs(delta: int) -> list[list[int]]:
    """Traverse after a cut so a wrapping run is never split."""
    cuts = {i for i in range(SIZE) if (delta >> i ^ delta >> ((i + 1) % SIZE)) & 1}
    check(len(cuts) >= 2, "expected nonconstant XOR")
    start = min(cuts)
    runs: list[list[int]] = []
    for k in range(1, SIZE + 1):
        j = (start + k) % SIZE
        if j not in cuts and (j - 1) % SIZE not in cuts:
            if (j - 2) % SIZE in cuts:
                runs.append([])
            runs[-1].append(j)
    return runs


def patterns(runs: list[list[int]]) -> Iterator[tuple[int, tuple[int, ...], int]]:
    """Yield first, component sizes, and the number of equivalent choices."""
    edges = sum(len(run) - 1 for run in runs)
    for slopes in product((0, 1), repeat=edges):
        changes = iter(slopes)
        first = 0
        sizes = []
        for run in runs:
            bit = 0
            sizes.append(1)
            for j in run[1:]:
                if next(changes):
                    bit ^= 1
                    sizes[-1] += 1
                else:
                    sizes.append(1)
                first |= bit << j
        yield first, tuple(sorted(sizes)), 1 << (SIZE - edges)


def adaptive_obstruction() -> dict[str, int]:
    """Three adaptive absolute references always leave some pair unresolved.

    Write x for the unknown word XOR the first reference. Let a,b be the
    next two references XOR the first. A response with f free vertices
    has at most p(f) values, and just one if all f are isolated even
    before the slope test. First retain the f=1 words. Next require x XOR a
    to have one free vertex or two isolated ones, choosing the larger set.
    For each b check a pigeonhole collision among the retained x XOR b.
    These are necessary upper bounds on the number of distinct replies
    regardless of the absolute words. Constant XOR is excluded throughout.
    """
    classes = range(WORDS // 2)
    groups: list[list[int]] = [[] for _ in range(8)]
    for d in range(1, len(classes)):
        runs = free_runs(d)
        f = sum(map(len, runs))
        if f <= 5:
            groups[f].append(d)
        if f in (2, 3) and len(runs) == f:
            groups[4 + f].append(d)
    capacities = [len(list(partitions(f))) for f in range(6)] + [1, 1]
    shifted = [[sum(1 << (d ^ a) for d in group) for group in groups] for a in classes]
    first = shifted[0][1]
    smallest = len(classes)
    for positions in shifted:
        remaining = max(first & positions[1], first & positions[6], key=int.bit_count)
        smallest = min(smallest, remaining.bit_count())
        for last in shifted:
            for mask, cap in zip(last, capacities, strict=True):
                if (remaining & mask).bit_count() > cap:
                    break
            else:
                raise ValueError("missing third-response obstruction")
    return {
        "classes_after_first_reply": first.bit_count(),
        "minimum_classes_after_second_reply": smallest,
        "third_reply_collisions_checked": len(classes) ** 2,
        "adaptive_lower_bound": 4,
    }


def audit() -> dict[str, object]:
    counts = {
        part: (1 << (3 * SIZE - 2 * f)) * prod(map(path_weight, part))
        for f in range(SIZE - 2)
        for part in partitions(f)
    }
    check(len(set(counts.values())) == len(counts) == 97, "partition collision")
    for part, count in counts.items():
        check(decode(count) == (SIZE, part), "Pell decoder mismatch")
    frequencies: Counter[tuple[int, ...]] = Counter()
    witnesses: dict[tuple[int, ...], tuple[int, int]] = {}
    checked = 0
    for delta in range(1, WORDS - 1):
        for first, part, weight in patterns(free_runs(delta)):
            second = first ^ delta
            check(count_eight(first, second) == counts[part], "transfer discrepancy")
            witnesses.setdefault(part, (first, second))
            frequencies[part] += weight
            checked += 1
    total = WORDS * (WORDS - 2)
    check(frequencies.keys() == counts.keys(), "missing partition")
    check(sum(frequencies.values()) == total, "missing word pairs")
    check(all(v % 8 == 0 for v in frequencies.values()), "class multiplicity")
    mean = Fraction(sum(counts[t] * n for t, n in frequencies.items()), total)
    return {
        "metric": "squared",
        "radius": 8,
        "ordered_pairs_with_nonconstant_xor": total,
        "unordered_distinct_class_pairs": total // 8,
        "transfer_products_checked": checked,
        "distinct_counts": len(counts),
        "mean_optimal_masks": [mean.numerator, mean.denominator],
        "absolute_reference_adversary": adaptive_obstruction(),
        "spectrum": [
            {
                "optimal_masks": n,
                "component_sizes": t,
                "ordered_word_pairs": frequencies[t],
                "unordered_class_pairs": frequencies[t] // 8,
                "example_words": witnesses[t],
            }
            for t, n in sorted(counts.items(), key=lambda item: item[1])
        ],
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
