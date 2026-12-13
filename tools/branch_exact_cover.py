"""Encode exact cover as a pair of integer twin-branch populations.

Input JSON has a universe list of distinct integers or strings and a sets
list of subsets. Each row index is a separate choice, including empty
and repeated sets. Returned indices are zero-based in the original input.

--triples requires at least six items, a multiple of three, and size three
for every row, with no duplicates. It uses a shorter target chain. Each
species has mass four. A single set of swaps acts on all draws.

The encoding is polynomial in the input size. Finding the first difference
can take exponential time and memory. Use small examples for analysis, or
--encode-only with --export DIR to write just the comparator inputs.
"""

import argparse
import json
from collections import Counter
from decimal import Decimal
from fractions import Fraction
from itertools import product
from math import factorial
from pathlib import Path

if __package__:
    from .exact_cover import masks, read_cli_problem
    from .parity_trellis import minimum_xor
    from .stereo_branch_law import compare
else:
    from exact_cover import masks, read_cli_problem
    from parity_trellis import minimum_xor
    from stereo_branch_law import compare


def _prepare(instance, triples):
    """Preserve the indexed covers while giving each chain a distinct support."""
    n, rows = masks(instance)
    if triples:
        if n < 6 or n % 3:
            raise ValueError("triples require a multiple of three items, at least six")
        if len(set(rows)) != len(rows) or any(row.bit_count() != 3 for row in rows):
            raise ValueError("expected distinct sets of exactly three items")
        return n, dict(enumerate(rows))

    # Different chains of length >= 2 already have private edge coordinates.
    # Duplicating one singleton's item in every set that contains it adds a
    # redundant coverage constraint and gives even those rows private edges.
    for item, count in Counter(rows).items():
        if item.bit_count() == 1 and count > 1:
            for i, row in enumerate(rows):
                if row & item:
                    rows[i] |= 1 << n
            n += 1
    expanded = {}
    auxiliary = -2
    for i, row in enumerate(rows):
        if row:
            expanded[i] = row
        else:
            # Cover these two fresh items by taking or skipping original row i.
            # Adjacent chains let the trellis forget the choice immediately.
            expanded[i] = expanded[auxiliary] = 3 << n
            n += 2
            auxiliary -= 1
    while n < 2:
        expanded[auxiliary] = 1 << n
        n += 1
        auxiliary -= 1
    return n, expanded


def _chain(items, offset):
    """One vertex per item. Bit offset+i joins vertices i and i+1."""
    result = list(items)
    for i in range(len(result) - 1):
        edge = 1 << (offset + i)
        result[i] |= edge
        result[i + 1] |= edge
    return result


def _chains(n, rows, triples):
    items = [1 << i for i in range(n)]
    if triples:
        # Put two leaves at each end of the path. For n=6 the target
        # triples in one-based coordinates are 127, 378, 489 and 569.
        items = [items[0] | items[1], *items[2:-2], items[-2] | items[-1]]
    chains = {-1: _chain(items, n)}
    offset = n + len(items) - 1
    for index, row in rows.items():
        if triples:
            chains[index] = [row]
        else:
            chain = _chain((1 << i for i in range(n) if row & (1 << i)), offset)
            chains[index] = chain
            offset += len(chain) - 1
    return chains, offset


def _settings(width, mask):
    sites = []
    while mask:
        bit = mask & -mask
        sites.append(bit.bit_length() - 1)
        mask ^= bit
    word = ["-"] * width
    for state in product("01", repeat=len(sites)):
        for i, bit in zip(sites, state, strict=True):
            word[i] = bit
        yield "".join(word), state.count("1") % 2


def encode(instance, triples=False):
    """Return (left, right, chains), with mandatory chain under key -1.

    Nonnegative keys identify input rows. Keys below -1 are skip or padding
    rows. The low bits name the universe items in input order, followed by
    any auxiliary items. Each remaining bit joins two adjacent chain vertices.
    A zero-XOR selection therefore takes or leaves each chain as a unit.
    At a species of arity d <= 3, each of the 2**(d-1) permitted states
    gets 2**(3-d) copies. Only the first target species changes parity.
    """
    return _populations(_prepare(instance, triples), triples)


def _populations(numbered, triples):
    n, rows = numbered
    chains, width = _chains(n, rows, triples)
    negative = chains[-1][0]
    left, right = {}, {}
    for chain in chains.values():
        for mask in chain:
            copies = 1 << (3 - mask.bit_count())
            for word, parity in _settings(width, mask):
                if not parity:
                    left[word] = copies
                if parity == (mask == negative):
                    right[word] = copies
    return left, right, chains


def _decode(certificate, chains):
    chosen = set()
    for factor in certificate:
        mask = sum(1 << i for i in factor["parity"])
        if factor["active"] != factor["parity"] or mask in chosen:
            raise ArithmeticError("expected distinct full-pattern parity factors")
        chosen.add(mask)
    selected = []
    for index, chain in chains.items():
        if chosen.issuperset(chain):
            chosen.difference_update(chain)
            selected.append(index)
    if chosen or -1 not in selected:
        raise ArithmeticError("expected the target and complete input chains")
    return sorted(i for i in selected if i != -1)


def _witness(numbered, result, chains, threshold):
    n, rows = numbered
    selected = _decode(result["certificate"], chains)
    parity = total = 0
    for i in selected:
        parity ^= rows[i]
        total += rows[i].bit_count()
    if parity != (1 << n) - 1:
        raise ArithmeticError("selection does not cover every item oddly")
    # With all multiplicities odd, total n means every item occurs once.
    if (result["first_difference"] == threshold) != (total == n):
        raise ArithmeticError("inconsistent distinguishing order")
    return [i for i in selected if i >= 0]


def _report(numbered, triples, populations):
    n, _ = numbered
    left, right, chains = populations
    result = compare(left, right)
    order = result["first_difference"]
    threshold = n - 2 + n // 3 if triples else 2 * n
    masks_in_order = [mask for chain in chains.values() for mask in chain]
    species = len(masks_in_order)
    negative = chains[-1][0]
    minimum = minimum_xor(((m << 1) | int(m == negative) for m in masks_in_order), 1)
    if order != (minimum.cost if minimum else None):
        raise ArithmeticError("orbit comparison and trellis minimum disagree")
    odd_cover = None if order is None else _witness(numbered, result, chains, threshold)
    witnesses = minimum.count if minimum else 0
    count = witnesses if order == threshold else 0
    # Every shortest support contributes all K! orderings. Each such list
    # of species has probability R**(-K) and separates the two populations.
    tv = (
        Fraction(factorial(threshold) * count, species**threshold)
        if count
        else Fraction(0)
    )
    return {
        **result,
        "threshold": threshold,
        "odd_cover": odd_cover,
        "cover": odd_cover if count else None,
        "count": count,
        "expanded_size": n,
        "minimum_witnesses": witnesses,
        "peak_states": minimum.peak_states if minimum else 0,
        # Exact Decimal conversion also works beyond the int string digit cap.
        "tv_at_threshold": str(tv)
        if tv.denominator == 1
        else f"{Decimal(tv.numerator)}/{Decimal(tv.denominator)}",
        "species": species,
        "sites": len(next(iter(left))),
        "mass": sum(left.values()),
    }


def analyze(instance, triples=False):
    """Decode a shortest distinguishing certificate into original row indices.

    A common swap means no odd cover exists. Otherwise odd_cover lists rows
    covering each item an odd number of times. The threshold is attained
    precisely for an exact cover, in which case cover gives the same rows.
    Count includes distinct indexed choices of duplicates and empty rows.
    Peak states counts the trellis in the returned chain order, or zero
    if the target is infeasible. TV is the exact total variation distance
    between the joint orbit laws at the threshold.
    """
    numbered = _prepare(instance, triples)
    return _report(numbered, triples, _populations(numbered, triples))


def main() -> None:
    """Read an exact cover instance and optionally export replayable populations."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("instance", type=Path)
    parser.add_argument("--triples", action="store_true")
    parser.add_argument("--export", type=Path, metavar="DIR")
    parser.add_argument("--encode-only", action="store_true")
    args = parser.parse_args()
    if args.encode_only and not args.export:
        parser.error("--encode-only requires --export DIR")
    try:
        instance = read_cli_problem(args.instance)
        numbered = _prepare(instance, args.triples)
        populations = _populations(numbered, args.triples)
        if args.export:
            args.export.mkdir(parents=True, exist_ok=True)
            for name, table in zip(("left", "right"), populations[:2], strict=True):
                text = "".join(f"{word} {mass}\n" for word, mass in table.items())
                (args.export / f"{name}.txt").write_text(text, encoding="ascii")
        if not args.encode_only:
            result = _report(numbered, args.triples, populations)
            report = json.dumps(result, indent=2)
            if args.export:
                (args.export / "result.json").write_text(
                    report + "\n", encoding="ascii"
                )
            print(report)
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
