"""Minimum XOR arity of a finite binary table with unary and pair restrictions.

Input JSON is {"words": ["000","011","101","110"]}, a nonempty support.
A hidden switch can be reused in different reports. The returned lift has
one row per word, with k consecutive slots per report, and site offsets.
Allow exactly those assignments satisfying every unary and binary projection
of the lift rows. Their decoded support is the input. The affine lower bound
is exact on cosets. Outside cosets the second search can be very expensive.
"""

import argparse
import json
from itertools import combinations, pairwise
from math import comb
from pathlib import Path


def basis(vectors):
    """Reduced binary basis, high pivot first."""
    rows = {}
    for x in vectors:
        for j in sorted(rows, reverse=True):
            if x >> j & 1:
                x ^= rows[j]
        if x:
            pivot = x.bit_length() - 1
            for j, old in rows.items():
                if old >> pivot & 1:
                    rows[j] ^= x
            rows[pivot] = x
    return tuple(rows[j] for j in sorted(rows, reverse=True))


def span(rows):
    result = [0]
    for v in rows:
        result.extend([w ^ v for w in result])
    return result


def transpose(rows, width):
    return tuple(
        sum(((v >> j) & 1) << i for i, v in enumerate(rows)) for j in range(width)
    )


def sparse_basis(rows):
    """Minimize the largest column weight among row bases of this span."""
    rows = tuple(rows)
    reduced = basis(rows)
    if not reduced:
        return 0, ()
    r = len(reduced)
    columns = set(transpose(reduced, max(reduced).bit_length())) - {0}
    best = max(v.bit_count() for v in columns)

    # Differences in a row traversal often give a much sparser basis.
    # Retain independent differences without listing the span.
    def thin(vectors):
        result = []
        for x in vectors:
            if len(basis([*result, x])) > len(result):
                result.append(x)
            if len(result) == r:
                break
        return tuple(result)

    if best <= 2:
        return best, reduced
    for sequence in (reduced, rows):
        alternate = thin(a ^ b for a, b in pairwise((0, *sequence)))
        if len(alternate) == r:
            weight = max(
                v.bit_count() for v in transpose(alternate, max(reduced).bit_length())
            )
            if weight < best:
                best, reduced = weight, alternate

    def extend(start, chosen, levels):
        # Enumerate in Gray order. Only the current independent rows
        # and their column loads are kept, never the full span.
        x = 0
        gray = (start - 1) ^ ((start - 1) >> 1)
        while gray:
            x ^= reduced[(gray & -gray).bit_length() - 1]
            gray &= gray - 1
        for i in range(start, (1 << r) - (r - len(chosen)) + 1):
            x ^= reduced[(i & -i).bit_length() - 1]
            if x & levels[-1] or len(basis((*chosen, x))) == len(chosen):
                continue
            new = (levels[0] | x,) + tuple(b | (x & a) for a, b in pairwise(levels))
            yield i + 1, (*chosen, x), new

    capacity = 0
    for k in range(1, best):
        capacity += comb(r, k)
        if capacity < len(columns):
            continue
        stack = [extend(1, (), (0,) * k)]
        while stack:
            step = next(stack[-1], None)
            if step is None:
                stack.pop()
            elif len(step[1]) == r:
                return k, step[1]
            else:
                stack.append(extend(*step))
    return best, reduced


def closure(rows):
    """Least majority-closed family of bit masks containing rows."""
    known = set(rows)
    current = []
    pending = sorted(known)
    while pending:
        x = pending.pop()
        for y, z in combinations(current, 2):
            m = (x & y) | ((x | y) & z)
            if m not in known:
                known.add(m)
                pending.append(m)
        current.append(x)
    return known


def lift_options(value, k, size):
    """Distinct nonempty column splits, oriented to exclude row zero.

    Repeated splits within one XOR cancel. Any remaining slots can be
    padded with zero. A constant report never needs any switches.
    """
    if not value:
        yield (0,) * k
        return

    # The other size-1 rows occupy positions 1,...,size-1 of a column.
    # Grow prefixes lazily. Materializing even the range of possible
    # splits before testing the first candidate costs exponential space.
    for count in range(1, k + 1):
        prefix = []
        last = value
        start = 2
        while True:
            if len(prefix) == count - 1:
                if last >= start:
                    yield tuple(prefix) + (last,) + (0,) * (k - count)
            elif start < (1 << size):
                prefix.append(start)
                last ^= start
                start += 2
                continue
            if not prefix:
                break
            old = prefix.pop()
            last ^= old
            start = old + 2


def exact_lift(words, width, k):
    """One lift per observed row. Bits of words are relative to row zero."""
    targets = transpose(words, width)
    mask = (1 << k) - 1

    def extensions(j, lifts):
        expected = {x & ((1 << (j + 1)) - 1) for x in words}
        for columns in lift_options(targets[j], k, len(words)):
            block = transpose(columns, len(words))
            extended = tuple(
                a | (b << (j * k)) for a, b in zip(lifts, block, strict=True)
            )
            # Projection commutes with majority closure, so a forbidden
            # prefix can never be repaired by adding later report slots.
            for row in closure(extended):
                prefix = sum(
                    (((row >> (i * k)) & mask).bit_count() & 1) << i
                    for i in range(j + 1)
                )
                if prefix not in expected:
                    break
            else:
                yield extended

    stack = [extensions(0, (0,) * len(words))]
    while stack:
        extended = next(stack[-1], None)
        if extended is None:
            stack.pop()
        elif len(stack) == width:
            return extended
        else:
            stack.append(extensions(len(stack), extended))
    return None


def bits(mask, width):
    return format(mask, f"0{width}b")[::-1] if width else ""


def solve(table):
    entries = table.get("words") if isinstance(table, dict) else None
    if (
        not isinstance(entries, list)
        or not entries
        or any(not isinstance(w, str) or not w or set(w) - {"0", "1"} for w in entries)
        or len(set(map(len, entries))) != 1
        or len(set(entries)) != len(entries)
    ):
        raise ValueError("expected distinct nonempty equal-width binary strings")
    labels = sorted(entries)
    width = len(labels[0])
    offset = int(labels[0][::-1], 2)
    words = tuple(int(w[::-1], 2) ^ offset for w in labels)
    lower, rows = sparse_basis(words)
    affine = len(words) == 1 << len(rows)
    valid = set(words)
    if affine:
        k = lower
        positions = {v: i for i, v in enumerate(span(rows))}

        def encode(x):
            result = ""
            for j in range(width):
                block = "".join(
                    str((positions[x] >> i) & 1)
                    for i, v in enumerate(rows)
                    if (v >> j) & 1
                )
                result += block.ljust(k, "0")
            return result

        lifted = [encode(x) for x in words]
    elif lower == 1 and all(
        ((a & b) | ((a | b) & c)) in valid for a, b, c in combinations(words, 3)
    ):
        k = 1
        lifted = [bits(w, width) for w in words]
    else:
        # One selector per nonreference word, at most one selector active.
        # Use this explicit construction at the upper endpoint.
        columns = transpose(words, width)
        upper = max(v.bit_count() for v in columns)
        changes = transpose(tuple(x ^ y for x, y in pairwise(words)), width)
        path_cost = max(v.bit_count() for v in changes)
        for k in range(max(2, lower), upper + 1):
            if k == path_cost:
                # Encode a row by the thresholds preceding it. Every
                # majority of threshold rows is one of those rows.
                cuts = []
                for change in changes:
                    used = [
                        ((1 << len(words)) - (1 << (i + 1)))
                        for i in range(len(words) - 1)
                        if change >> i & 1
                    ]
                    cuts.extend(used + [0] * (k - len(used)))
                pick = transpose(cuts, len(words))
            elif k == upper:
                selectors = []
                for v in columns:
                    used = [1 << i for i in range(1, len(words)) if v >> i & 1]
                    selectors.extend(used + [0] * (k - len(used)))
                pick = transpose(selectors, len(words))
            else:
                pick = exact_lift(words, width, k)
            if pick is not None:
                lifted = [bits(x, width * k) for x in pick]
                break
    return {
        "words": labels,
        "affine": affine,
        "rank": len(rows),
        "affine_lower_bound": lower,
        "basis": [bits(v, width) for v in rows],
        "arity": k,
        "offset": labels[0],
        "lifts": lifted,
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    args = parser.parse_args()
    try:
        print(
            json.dumps(
                solve(json.loads(args.input.read_text(encoding="utf8"))), indent=2
            )
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
