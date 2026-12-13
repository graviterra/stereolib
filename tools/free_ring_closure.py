"""Extend an explicit or affine E/Z table by independently variable sites.

Input is {"words": ["ZZ", "ZE", "EE"]} or an affine {"offset": "00",
"generators": ["11"]}. Optional "preserve" lists nonzero binary masks
on the original sites whose parity is constant across the table. These
checks survive projected saturation. All sites after the original word
are free. A complete word has one lift up to negation. Use --word to
request its signs.
"""

import argparse
import json
import sys
from pathlib import Path

from affine_ring_closure import for_json
from contact_codes import basis
from table_ring_closure import _branch, _equation

# Bit x is the negative-sign indicator for input x. Pairs read x0,x0,x1,x2.
MASKS = (132, 46, 108, 198, 156, 80, 250, 10, 228, 160, 54, 136)
ROWS = (
    (-2, 0, -1, 0, 1, 0, -1, 1, 2, 0, 0, 0),
    (-2, 0, 0, 1, 1, 0, -1, 0, 0, 1, 0, 0),
    (0, -2, 1, 0, 0, -1, 0, 1, 0, 0, 1, 0),
    (-2, 2, -1, 1, 0, 1, -1, -2, 0, 0, 0, 2),
)


def _bits(word, n=None, *, binary=False):
    if not isinstance(word, str) or not word or (n is not None and len(word) != n):
        raise ValueError("invalid word width")
    if not (set(word) <= set("01") or (not binary and set(word) <= set("ZE"))):
        raise ValueError("expected a binary string" if binary else "expected 01 or ZE")
    return tuple(int(c in "E1") for c in word)


def _check_limit(size, max_sites):
    if max_sites is not None and size > max_sites:
        raise ValueError("output exceeds site limit")


def _requests(rows, n, base, max_sites):
    """Reserve all new sites before expanding words or reducing generators."""
    _check_limit(base + 7 * len(rows), max_sites)
    masks = []
    extra = 0
    for row in rows:
        mask = sum(x << i for i, x in enumerate(_bits(row, n, binary=True)))
        if not mask:
            raise ValueError("preserve masks must be nonzero")
        d = (mask.bit_count() + 2).bit_length() + 1
        extra += 2 * d + 1
        _check_limit(base + extra, max_sites)
        masks.append((mask, d))
    return masks, extra


def _preserved(masks, offset, directions):
    blocks = []
    for mask, d in masks:
        if any((v & mask).bit_count() % 2 for v in directions):
            raise ValueError("preserve mask has nonconstant parity")
        support = [i for i in range(mask.bit_length()) if mask >> i & 1]
        blocks.append((support, (offset & mask).bit_count() % 2, d))
    return blocks


def _plan(data, max_sites):
    if not isinstance(data, dict) or not data:
        raise ValueError("expected a JSON object")
    requested = data.get("preserve", [])
    fields = data.keys() - {"preserve"}
    if not fields or not isinstance(requested, list):
        raise ValueError("expected a table with an optional list of preserve masks")
    if fields == {"words"}:
        raw = data["words"]
        if not isinstance(raw, list) or not raw:
            raise ValueError("expected a nonempty list of words")
        if not isinstance(raw[0], str):
            raise ValueError("invalid word width")
        n = len(raw[0])
        filler = max(0, len(raw) - n)
        masks, _ = _requests(requested, n, 9 * n + filler, max_sites)
        words = [_bits(w, n) for w in raw]
        if len(set(words)) != len(words):
            raise ValueError("duplicate reading")
        blocks = []
        if masks:
            values = [sum(x << i for i, x in enumerate(w)) for w in words]
            blocks = _preserved(masks, values[0], [x ^ values[0] for x in values])
        return n, list(range(n)), filler, {"method": "explicit"}, words, blocks
    if (
        fields != {"offset", "generators"}
        or not isinstance(data["generators"], list)
        or not isinstance(data["offset"], str)
    ):
        raise ValueError("expected words or offset and generators")
    n = len(data["offset"])
    k = len(data["generators"])
    if k > n:
        raise ValueError("generators must be independent")
    tail = n + 8 * (n - k)
    masks, extra = _requests(requested, n, max(2, tail), max_sites)
    offset = sum(x << i for i, x in enumerate(_bits(data["offset"], binary=True)))
    vectors = [
        sum(x << i for i, x in enumerate(_bits(w, n, binary=True)))
        for w in data["generators"]
    ]
    reduced = basis(vectors)
    if len(vectors) != len(reduced):
        raise ValueError("generators must be independent")
    pivots = {v.bit_length() - 1: v for v in reduced}
    gadgets = [i for i in range(n) if i not in pivots]
    # Compute carry widths before expanding potentially dense supports.
    columns = [sum((v >> i & 1) << j for j, v in pivots.items()) for i in gadgets]
    parities = [
        ((c | (1 << i)) & offset).bit_count() % 2
        for i, c in zip(gadgets, columns, strict=True)
    ]
    widths = [
        ((1 + c.bit_count() - b) // 2).bit_length()
        for c, b in zip(columns, parities, strict=True)
    ]
    filler = sum(widths)
    _check_limit(max(2, tail + filler) + extra, max_sites)
    checks = [
        ([i] + [j for j in pivots if c >> j & 1], b, width)
        for i, c, b, width in zip(gadgets, columns, parities, widths, strict=True)
    ]
    return (
        n,
        gadgets,
        filler,
        {"method": "affine", "checks": checks},
        None,
        _preserved(masks, offset, vectors),
    )


def _layout(site, start):
    """Positions of the 12 old signs in the flattened final arm list."""
    i = 2 * start
    return (
        i + 4,
        i + 6,
        2 * site,
        2 * site + 1,
        i,
        i + 1,
        i + 2,
        i + 3,
        i + 8,
        i + 10,
        i + 12,
        i + 14,
    )


def _explicit_branch(words):
    """Return the branch equations and binary selectors, padding by Z if needed."""
    n, r = len(words[0]), len(words)
    if r <= n or r <= 2:
        rows, samples, _ = _branch([w + (0,) * max(0, r - n) for w in words])
        return rows, ["".join(map(str, s)) for s in samples]

    # Same order and two-branch selector as _branch on r sites. Only
    # store the final strings, with one temporary sample at a time.
    j = next(i for i in range(n) if 0 < sum(w[i] for w in words) < r)
    order = sorted(range(r), key=lambda z: words[z][j])
    a = sum(1 - w[j] for w in words)
    if a < r - a:
        order.reverse()
        a = r - a
    positions = [2 * i for i in range(r) if i != j]
    first, other = positions[:a], positions[a:]
    samples = [""] * r
    for index, z in enumerate(order):
        sample = bytearray(b"0") * (2 * r)
        if index == a:
            selected = first
        elif index < a:
            selected = [first[index]]
        else:
            selected = [other[index - a - 1]]
        for i in selected:
            sample[i : i + 2] = b"11"
        for i, bit in enumerate(words[z]):
            sample[2 * i + 1] ^= bit  # ASCII 0 and 1 differ in their low bit.
        samples[z] = sample.decode("ascii")

    def rows():
        anchor, header = 2 * j, 2 * j + 1
        flip = 1 - 2 * words[order[0]][j]
        terms = [(p, 1) for p in first] + [(p, a) for p in other]
        row = _equation(2 * r, anchor, [*terms, (header, 1 - a)], 1)
        row[header] *= flip
        yield row
        # Every padded second-arm equation identifies it with its first
        # arm. Those indices already coincide in the packed equation.
        for p in positions[: n - 1]:
            values = [int(samples[z][p + 1]) for z in order]
            c = values[a] - sum(values[:a])
            terms = list(zip(first, values[:a], strict=True))
            terms.extend(
                (q, v - c) for q, v in zip(other, values[a + 1 :], strict=True)
            )
            row = _equation(2 * r, anchor, [*terms, (header, c), (p + 1, -1)])
            row[header] *= flip
            yield row

    return rows(), samples


def _weights(d):
    return [1, *(1 << j for j in range(d - 1)), 1]


def compile_table(data, *, max_sites=None):
    n, gadgets, filler, plan, words, blocks = _plan(data, max_sites)
    tail = n + 8 * len(gadgets)
    base_sites = max(2, tail + filler)
    total = base_sites + sum(2 * d + 1 for _, _, d in blocks)
    if "preserve" in data:
        plan.update(base_sites=base_sites, preserve=blocks)
    flat = [0] * (2 * total)
    place = 1
    count = 0

    def equation(terms):
        # Sparse version of the packed even-residual construction. Combine
        # coincident columns before choosing the radix.
        nonlocal count, place
        line = {}
        for index, value in terms:
            line[index] = line.get(index, 0) + value
        size = sum(abs(a) for a in line.values())
        if not size:
            return
        if size % 2:
            raise ArithmeticError("odd residual")
        for j, a in line.items():
            flat[j] += place * a
        place *= 1 + size // 2
        count += 1

    old = list(range(2 * n))
    for k, i in enumerate(gadgets):
        positions = _layout(i, n + 8 * k)
        old[2 * i : 2 * i + 2] = positions[:2]
        for row in ROWS:
            equation(zip(positions, row, strict=True))
    if words is not None:
        # Padding by Z identifies the two signs on each added site.
        # Keep just the first sign and supply an independent companion.
        for i in range(tail, base_sites):
            old.extend((2 * i, 2 * i))
        equations, samples = _explicit_branch(words)
        for row in equations:
            equation((j, a) for j, a in zip(old, row, strict=True) if a)
        plan["selectors"] = {
            "".join("ZE"[b] for b in w): s for w, s in zip(words, samples, strict=True)
        }
    else:
        anchor = old[0]
        if tail == 1 and not filler:
            equation([(2, 1), (anchor, -1)])
        for i in range(1, n):
            equation([(old[2 * i], 1), (anchor, -1)])
        start = tail
        for support, parity, width in plan["checks"]:
            weights = [2 << j for j in range(width)]
            equation(
                [(old[2 * i + 1], 1) for i in support]
                + [(2 * (start + j), -a) for j, a in enumerate(weights)]
                + [(anchor, 2 * parity - len(support) + sum(weights))]
            )
            start += width

    # The anchor and support refer to visible arms, even at masked sites.
    # The first d+1 new pairs are (z, x_j). The next d expose one signed
    # digit q_j apiece, with a free companion.
    start = base_sites
    for support, parity, d in blocks:
        for j in range(start, start + d + 1):
            equation([(2 * j, 1), (0, -1)])
        digits = start + d + 1
        equation(
            [(2 * i, 1) for i in support]
            + [(2 * i + 1, -1) for i in support]
            + [(0, -2 * parity)]
            + [(2 * (start + j) + 1, 2 * w) for j, w in enumerate(_weights(d))]
            + [(2 * (digits + j), -(2 << j)) for j in range(d)]
        )
        start = digits + d
    return {
        **plan,
        "original": n,
        "sites": total,
        "added": total - n,
        "gadgets": gadgets,
        "equations": count,
        "coefficients": list(zip(flat[::2], flat[1::2], strict=True)),
    }


def witness(result, word):
    """Read a compiled certificate, including its optional hexadecimal encoding."""
    n = result["original"]
    w = _bits(word, result["sites"])
    base_sites = result.get("base_sites", len(w))
    tail = n + 8 * len(result["gadgets"])
    signs = [1] * (2 * len(w))
    if result["method"] == "explicit":
        key = "".join("ZE"[x] for x in w[:n])
        selector = result["selectors"].get(key)
        if selector is None:
            raise ValueError("word is outside the table")
        selector_bits = _bits(selector, 2 * (n + base_sites - tail), binary=True)
        expected = w[:n] + (0,) * (base_sites - tail)
        if any(
            selector_bits[2 * i] ^ selector_bits[2 * i + 1] != b
            for i, b in enumerate(expected)
        ):
            raise ValueError("selector disagrees with original or padded reading")
        values = [1 - 2 * x for x in selector_bits]
        old = values[: 2 * n]
        extra = values[2 * n :: 2]
    else:
        old = [s for b in w[:n] for s in (1, 1 - 2 * b)]
        extra = []
        for support, parity, width in result["checks"]:
            weight = sum(w[i] for i in support)
            if weight % 2 != parity:
                raise ValueError("word violates a parity check")
            extra.extend(1 - 2 * ((weight >> (j + 1)) & 1) for j in range(width))
    signs[: 2 * n] = old
    for k, i in enumerate(result["gadgets"]):
        start = n + 8 * k
        x = w[i] + 2 * w[start] + 4 * w[start + 1]
        row = [1 - 2 * ((m >> x) & 1) for m in MASKS]
        scale = row[0] * old[2 * i]
        for pos, a in zip(_layout(i, start), row, strict=True):
            signs[pos] = a * scale
        for j in range(start + 2, start + 8):
            signs[2 * j + 1] = signs[2 * j] * (1 - 2 * w[j])
    if tail == 1 and not extra:
        extra.append(1)
    for j, a in enumerate(extra, tail):
        signs[2 * j : 2 * j + 2] = [a, a * (1 - 2 * w[j])]
    start = base_sites
    z = signs[0]
    for support, parity, d in result.get("preserve", []):
        target = sum(signs[2 * i] - signs[2 * i + 1] for i in support) // 2 - parity * z
        for i, weight in enumerate(_weights(d), start):
            x = z * (1 - 2 * w[i])
            signs[2 * i : 2 * i + 2] = [z, x]
            target += weight * x
        # Signed binary digits represent exactly the odd targets in this
        # interval. Each set bit of negative selects a digit of sign -1.
        limit = (1 << d) - 1
        if target % 2 == 0 or abs(target) > limit:
            raise ArithmeticError("invalid signed binary target")
        negative = (limit - target) // 2
        start += d + 1
        for j in range(d):
            i = start + j
            q = 1 - 2 * ((negative >> j) & 1)
            signs[2 * i : 2 * i + 2] = [q, q * (1 - 2 * w[i])]
        start += d
    if any(s not in (-1, 1) for s in signs):
        raise ArithmeticError("invalid witness sign")
    lifts = list(zip(signs[::2], signs[1::2], strict=True))
    coeffs = result["coefficients"]
    if result.get("coefficient_encoding") == "hex":
        coeffs = [(int(a, 0), int(b, 0)) for a, b in coeffs]
    if tuple(int(s != t) for s, t in lifts) != w or sum(
        a * s + b * t for (a, b), (s, t) in zip(coeffs, lifts, strict=True)
    ):
        raise ArithmeticError("invalid witness")
    return lifts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--word", help="complete reading including the added sites")
    parser.add_argument(
        "--large", action="store_true", help="lift the 4096-site output limit"
    )
    args = parser.parse_args()
    try:
        result = compile_table(
            json.loads(args.input.read_text(encoding="utf-8")),
            max_sites=None if args.large else 4096,
        )
        if args.word is not None:
            result["lift"] = witness(result, args.word)
        json.dump(for_json(result), sys.stdout, indent=2)
        print()
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
