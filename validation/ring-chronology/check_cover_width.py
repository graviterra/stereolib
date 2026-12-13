"""Exhaust tiny odd-cover trellises before and after chain encoding.

For a feasible affine binary code C, a cut with projections L,R has
|L| |R| / |C| live syndromes. Copying a choice, even complemented, changes
the projection sizes only when its first or last copy crosses the cut.
Fixed coordinates do not affect them. Grouping copies in first-use order
can only decrease the peak. A cut inside a block adds at most one bit
to the preceding boundary, so the two optimized widths differ by 0 or 1.

Here we enumerate solutions of the actual XOR systems independently, check
the live syndromes directly, and enumerate all interleavings up to permuting
copies of the same bit and inserting constants. Width means log2 of peak
live states for feasible systems, with no pruning by objective value.
"""

import sys
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, permutations
from math import factorial, prod
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import stereo_branch_law
from branch_exact_cover import encode
from parity_trellis import minimum_xor


def solutions(columns, target):
    """Walk every indexed subset once in Gray-code order."""
    result = set()
    residual = target
    for i in range(1 << len(columns)):
        if i:
            residual ^= columns[(i & -i).bit_length() - 1]
        if not residual:
            result.add(i ^ (i >> 1))
    return result


def cut_function(columns, words):
    """Compare actual prefix syndromes to the projection formula."""
    full = (1 << len(columns)) - 1

    @cache
    def syndrome(bits):
        if not bits:
            return 0
        low = bits & -bits
        return columns[low.bit_length() - 1] ^ syndrome(bits ^ low)

    @cache
    def width(prefix):
        left = {w & prefix for w in words}
        right = {w & (full ^ prefix) for w in words}
        live = len({syndrome(x) for x in left})
        assert live * len(words) == len(left) * len(right)
        assert live & (live - 1) == 0
        return live.bit_length() - 1

    return width


def expanded(n, rows, triples):
    """Locate the constant columns and the signed copies of each input bit."""
    instance = {
        "universe": list(range(n)),
        "sets": [[i for i in range(n) if row >> i & 1] for row in rows],
    }
    _, _, chains = encode(instance, triples=triples)
    columns, fixed = [], []
    blocks = [[] for _ in rows]
    complements = 0
    empty = [i for i, row in enumerate(rows) if not row]
    skips = {-2 - j: i for j, i in enumerate(empty)}
    for key, chain in chains.items():
        for mask in chain:
            index = len(columns)
            columns.append((mask << 1) | int(mask == chains[-1][0]))
            if key in skips:
                blocks[skips[key]].append(index)
                complements |= 1 << index
            elif key < 0:
                fixed.append(index)
            else:
                blocks[key].append(index)
    return columns, fixed, blocks, complements


def interleavings(blocks, width, grouped):
    """Keep a canonical order within each block, testing every block shuffle."""
    used = [0] * len(blocks)

    def visit(prefix, order, peak):
        more = False
        for i, block in enumerate(blocks):
            if used[i] == len(block):
                continue
            more = True
            child = prefix | (1 << block[used[i]])
            first = order if used[i] else (*order, i)
            used[i] += 1
            yield from visit(child, first, max(peak, width(child)))
            used[i] -= 1
        if not more:
            assert grouped[order] <= peak
            yield peak

    counts = Counter(visit(0, (), 0))
    permutations_per_order = prod(factorial(len(block)) for block in blocks)
    assert counts.total() * permutations_per_order == factorial(sum(map(len, blocks)))
    return counts


def check(n, rows, triples=False):
    target = (1 << n) - 1
    raw = solutions(rows, target)
    columns, fixed, blocks, complements = expanded(n, rows, triples)
    encoded = solutions(columns, 1)
    constants = sum(1 << j for j in fixed)
    copies = [sum(1 << j for j in block) for block in blocks]
    assert encoded == {
        constants
        | (complements ^ sum(mask for i, mask in enumerate(copies) if x >> i & 1))
        for x in raw
    }
    if not raw:
        assert minimum_xor(rows, target) is None and minimum_xor(columns, 1) is None
        return None
    before = cut_function(rows, raw)
    after = cut_function(columns, encoded)
    grouped = {}
    original = {}
    for order in permutations(range(len(rows))):
        prefix = seen = peak = old = 0
        for i in order:
            previous = before(seen)
            for j in blocks[i]:
                prefix |= 1 << j
                assert after(prefix) <= previous + 1
                peak = max(peak, after(prefix))
            seen |= 1 << i
            assert after(prefix) == before(seen)
            old = max(old, before(seen))
        original[order] = old
        grouped[order] = peak
        assert old <= peak <= old + 1
        direct = minimum_xor([rows[i] for i in order], target)
        sequence = fixed + [j for i in order for j in blocks[i]]
        compiled = minimum_xor([columns[j] for j in sequence], 1)
        assert (direct.peak_states, compiled.peak_states) == (1 << old, 1 << peak)
    shuffled = interleavings(blocks, after, grouped)
    low, high = min(original.values()), min(shuffled)
    assert high == min(grouped.values()) and low <= high <= low + 1
    return low, high, shuffled


def check_order_effect():
    """Sorting the masks separates all singletons from their paired choices."""
    pairs = 10
    rows = [x << (2 * i) for i in range(pairs) for x in (1, 2, 3)]
    columns, _, _, _ = expanded(2 * pairs, rows, False)
    grouped = minimum_xor(columns, 1)
    separated = minimum_xor(sorted(columns), 1)
    for result in (grouped, separated):
        assert (result.cost, result.count) == (4 * pairs, 1 << pairs)
    assert (grouped.peak_states, separated.peak_states) == (2, 1 << pairs)
    instance = {
        "universe": list(range(2 * pairs)),
        "sets": [[i for i in range(2 * pairs) if row >> i & 1] for row in rows],
    }
    left, right, _ = encode(instance)

    # Observe the comparator's actual input before its generator is consumed.
    def same_order(values, target):
        actual = list(values)
        assert actual == columns
        return minimum_xor(actual, target)

    with patch.object(
        stereo_branch_law, "minimum_xor", side_effect=same_order
    ) as traced:
        assert stereo_branch_law.compare(left, right)["first_difference"] == 4 * pairs
        assert traced.call_count == 1
    print("Ten disjoint pairs need 2 live states in chain order, 1024 in mask order.")


def main():
    changes = Counter()
    shuffles = 0
    for n in range(4):
        for m in range(4):
            for rows in combinations_with_replacement(range(1 << n), m):
                result = check(n, rows)
                if result is None:
                    changes["infeasible"] += 1
                else:
                    low, high, histogram = result
                    changes[high - low] += 1
                    shuffles += histogram.total()
    assert check(2, (3, 3, 3)) == (1, 2, Counter({2: 90}))
    assert check(0, (0, 0)) == (0, 1, Counter({1: 2, 2: 68}))
    # Single-column candidate triples and constant target bits preserve width.
    assert check(6, (7, 56, 11, 52, 19, 44), triples=True) == (2, 2, Counter({2: 720}))
    # Five distinct pairs 13,14,34,23,24 have kernel (a,a,a+b,b,b).
    # After doubling, no one form can fill either half of a ten-column order.
    assert check(4, (5, 9, 12, 6, 10)) == (1, 2, Counter({2: 113400}))
    print("Indexed families up to row order", dict(changes), "shuffles", shuffles)
    print(
        "Repeated pair and five distinct pairs both require 2 states before and 4 after."
    )
    check_order_effect()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    main()
