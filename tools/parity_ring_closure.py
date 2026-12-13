"""Compile parity blocks with a prescribed projected saturation.

{"lengths":[8,9],"parity":"01","release":["11"]} gives two consecutive
blocks of even then odd E count. Under integer saturation the possible
block parity changes span the release vectors. No sites are added. A
requested word gives one sign assignment, which need not be unique.
"""

import argparse
import json
import sys
from itertools import product
from pathlib import Path

from affine_ring_closure import for_json, pack
from contact_codes import basis
from table_ring_closure import _annihilator

NORMALS = (
    (1, -1, -3, 0, -3, -1, -1, 0),
    (7, 5, -8, 9, 2, -2, 0, -13),
)


def _binary(s, n):
    if not isinstance(s, str) or len(s) != n or not set(s) <= {"0", "1"}:
        raise ValueError(f"expected {n} binary digits")
    return int(s[::-1], 2)


def near_unique(n):
    """Rows of the four-variable map for a single long block."""
    if n < 11:
        raise ValueError("at least 11 sites required")
    triangle = [(0, 1), (1, 2), (2, 0)]
    star = [(0, 1), (0, 2), (0, 3)]
    rows = [(1, *signs) for signs in product((1, -1), repeat=3)]
    rows.extend([(1, 1, 1, 1)] * (n - 11))
    rows.extend(
        tuple(int(i in edge) for i in range(4))
        for edge in (triangle if n % 2 else star)
    )
    return rows


def _relations(lengths, releases):
    """Linear equations on vertex sums, indexed by block and vertex."""
    if len(lengths) == 1 and releases and lengths[0] >= 11:
        columns = list(zip(*near_unique(lengths[0]), strict=True))
        rows, _, _ = _annihilator(columns)
        for row in rows:
            yield [(0, j, a) for j, a in enumerate(row) if a]
        return
    pivots = {v.bit_length() - 1: v for v in releases}
    for block, length in enumerate(lengths):
        if block in pivots:
            for row in NORMALS:
                yield [(block, j, a) for j, a in enumerate(row) if a]
            for j in range(8, length):
                yield [(block, j, 1)]
        else:
            sources = [i for i, v in pivots.items() if v >> block & 1]
            for j in range(length):
                terms = [(block, j, 1)]
                if j < 8:
                    terms.extend((i, j, -1) for i in sources)
                yield terms


def _equations(lengths, parity, releases):
    offsets = []
    n = 0
    for length in lengths:
        offsets.append(n)
        n += length
    for terms in _relations(lengths, releases):
        row = [0] * (2 * n)
        for block, j, a in terms:
            current = offsets[block] + j
            prev = offsets[block] + (j - 1) % lengths[block]
            flip = j == 0 and lengths[block] % 2 != int(parity[block])
            row[2 * current] += -a if flip else a
            row[2 * prev + 1] += a
        yield row


def compile_table(data, *, max_sites=None):
    if not isinstance(data, dict) or set(data) != {"lengths", "parity", "release"}:
        raise ValueError("expected lengths, parity and release")
    lengths, parity, masks = data["lengths"], data["parity"], data["release"]
    if (
        not isinstance(lengths, list)
        or not lengths
        or not all(type(x) is int and x > 0 for x in lengths)
        or sum(lengths) < 2
    ):
        raise ValueError("expected positive block lengths totaling at least two")
    n = sum(lengths)
    if max_sites is not None and n > max_sites:
        raise ValueError("input exceeds site limit")
    _binary(parity, len(lengths))
    if not isinstance(masks, list) or not all(isinstance(s, str) for s in masks):
        raise ValueError("expected a list of binary release directions")
    releases = basis(_binary(s, len(lengths)) for s in masks)
    if any(
        length < 8 and any(v >> i & 1 for v in releases)
        for i, length in enumerate(lengths)
    ):
        raise ValueError(
            "each block affected by a release must have at least eight sites"
        )
    return {
        "sites": n,
        "lengths": lengths,
        "parity": parity,
        "release_basis": [format(v, f"0{len(lengths)}b")[::-1] for v in releases],
        "word_rank": n - len(lengths),
        "projected_saturation_rank": n - len(lengths) + len(releases),
        "coefficients": pack(_equations(lengths, parity, releases), 2 * n),
    }


def witness(result, word):
    n = result["sites"]
    if (
        not isinstance(word, str)
        or len(word) != n
        or not (set(word) <= set("01") or set(word) <= set("ZE"))
    ):
        raise ValueError("expected a full word on 01 or ZE")
    pairs = []
    for length, bit in zip(result["lengths"], result["parity"], strict=True):
        segment = word[len(pairs) : len(pairs) + length]
        if sum(ch in "1E" for ch in segment) % 2 != int(bit):
            raise ValueError("word violates a block parity")
        first = 1
        for ch in segment:
            second = -first if ch in "1E" else first
            pairs.append((first, second))
            first = -second
    coeffs = result["coefficients"]
    if result.get("coefficient_encoding") == "hex":
        coeffs = [(int(a, 0), int(b, 0)) for a, b in coeffs]
    if len(pairs) != n or sum(
        a * s + b * t for (a, b), (s, t) in zip(coeffs, pairs, strict=True)
    ):
        raise ArithmeticError("invalid sign witness")
    return pairs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--word", help="return a sign witness for one allowed word")
    parser.add_argument(
        "--large",
        action="store_true",
        help="lift 2,048-site limit (quadratic work or more)",
    )
    args = parser.parse_args()
    try:
        result = compile_table(
            json.loads(args.input.read_text(encoding="utf-8")),
            max_sites=None if args.large else 2048,
        )
        if args.word is not None:
            result["lift"] = witness(result, args.word)
        json.dump(for_json(result), sys.stdout, indent=2)
        print()
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
