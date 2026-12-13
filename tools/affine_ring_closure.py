"""Compile an affine binary relation to arm coefficients of one projected ring.

Input JSON has an offset and a list of generators, all binary strings of
equal length. Each coordinate is an alkene (Z=0, E=1), followed by any
forced-Z sites. The two signs at a site multiply to +1 at Z and -1 at E.
Their dot product with the flattened coefficient list must vanish. With
--simplex R take all nonzero R-bit columns in increasing order (R>=2).
When any coefficient exceeds 2000 bits, all coefficients are signed hex
strings (parse with int(value, 0)), flagged by coefficient_encoding.
This tool constructs the integer closure equation. See the note for geometry.
"""

import argparse
import json
from pathlib import Path

from contact_codes import basis, bits, transpose

GRAY = (0, 1, 3, 2, 6, 7, 15, 11, 9, 13, 5, 4, 12, 14, 10, 8)
FANO = (
    (168, 97),
    (59, -328),
    (-320, -253),
    (-345, 262),
    (1, 237),
    (192, 110),
    (118, 2),
)


def pack(equations, width):
    """Mixed radix encoding of homogeneous integer equations on signs."""
    out = [0] * width
    place = 1
    for row in equations:
        if sum(row) % 2:
            raise ValueError("a packed row must have even sum")
        out = [x + place * y for x, y in zip(out, row, strict=True)]
        place *= 1 + sum(map(abs, row)) // 2
    return list(zip(out[::2], out[1::2], strict=True))


def simplex_rows(r):
    """Eliminate the shared scalar from t - A s = (1-d) g."""
    n = (1 << r) - 1

    def equation(j):
        a = [((i & j).bit_count() & 1) ^ (i == j) for i in range(1, n + 1)]
        row = [x for i, v in enumerate(a, 1) for x in (-v, int(i == j))]
        return row, 1 - sum(a)

    first, c = equation(1)
    for j in range(2, n + 1):
        row, d = equation(j)
        yield [c * x - d * y for x, y in zip(row, first, strict=True)]


def simplex(r):
    if r < 2:
        raise ValueError("simplex rank must be at least two")
    if r == 2:
        return [(1, 2), (-2, 4), (-4, -1)]
    if r == 3:
        return list(FANO)
    return pack(simplex_rows(r), 2 * ((1 << r) - 1))


def null_basis(rows, n):
    """Systematic checks. Each nonpivot is a new check index."""
    reduced = basis(rows)
    pivots = {v.bit_length() - 1 for v in reduced}
    return tuple(
        (1 << j) | sum(1 << (v.bit_length() - 1) for v in reduced if v >> j & 1)
        for j in range(n)
        if j not in pivots
    )


def avoid_heavy(columns, d):
    """At d=5 avoid one vector. At d=6 avoid a seven-element circuit.

    Choose preimages of forbidden vectors outside the column set.
    Return the images of the coordinate units, or None on failure.
    """
    if d == 5:
        absent = next((x for x in range(1, 32) if x not in columns), None)
        if absent is None:
            return None
        bit = absent & -absent
        return tuple((1 << i) ^ (31 ^ absent if 1 << i == bit else 0) for i in range(d))
    if d != 6:
        raise ValueError("need dimension five or six")
    available = set(range(1, 64)) - columns

    def choose(start, total, images):
        level = len(images).bit_length() - 1
        if level == 6:
            if total in available:
                return tuple(images[1 << j] for j in range(d))
            return None
        for x in range(start, 64):
            if x in available and x not in images:
                y = 63 ^ (1 << level)
                updated = images | {u ^ x: v ^ y for u, v in images.items()}
                result = choose(x + 1, total ^ x, updated)
                if result is not None:
                    return result
        return None

    return choose(1, 0, {0: 0})


def short_checks(checks, n):
    columns = transpose(checks, n)
    if all(v.bit_count() <= 4 for v in columns):
        return checks
    d = len(checks)
    if n - d <= 4:
        # Every nonunit column follows a subsequence of a balanced Gray cycle.
        repeated = [j for j, v in enumerate(columns) if v.bit_count() > 1]

        def key(x):
            return GRAY.index(sum(((x >> j) & 1) << i for i, j in enumerate(repeated)))

        order = sorted(checks, key=key)
        return tuple(x ^ y for x, y in zip([0] + order[:-1], order, strict=True))
    if d in (5, 6) and n <= (30 if d == 5 else 16):
        images = avoid_heavy(set(columns), d)
        if images is not None:
            out = [0] * d
            for x, v in zip(checks, images, strict=True):
                for j in range(d):
                    if v >> j & 1:
                        out[j] ^= x
            return tuple(out)
    return None


def edge_choices(checks, n, offset):
    """Vertices 0..d-1 are check rows. Vertex d absorbs odd column weights."""
    d = len(checks)
    columns = transpose(checks, n)
    pairs = []
    syndrome = 0
    for v in columns:
        ends = [i for i in range(d) if v >> i & 1]
        if len(ends) > 4:
            raise ValueError("need at most four incidences per column")
        ends.extend([d] * (4 - len(ends)))
        a, b, c, e = ends
        pairs.append(((a, b), (c, e)))
        syndrome ^= (1 << a) ^ (1 << b)
    # Swapping alternatives toggles the column. Full row rank lets us
    # absorb the initial boundary, then translate by the given offset.
    target = syndrome & ((1 << d) - 1)
    reduced = {}
    for j, v in enumerate(columns):
        mask = 1 << j
        while v:
            p = v.bit_length() - 1
            if p not in reduced:
                reduced[p] = (v, mask)
                break
            x, y = reduced[p]
            v ^= x
            mask ^= y
    if len(reduced) != d:
        raise ValueError("checks must be independent")
    while target:
        x, y = reduced[target.bit_length() - 1]
        offset ^= y
        target ^= x
    return [pair[::-1] if offset >> j & 1 else pair for j, pair in enumerate(pairs)]


def edge_coefficients(pairs, scores):
    coefs = []
    for (a, b), (c, d) in pairs:
        z = scores[a] - scores[b]
        e = scores[c] - scores[d]
        coefs.append((z + e, z - e))
    return coefs


def padded(checks, n, offset):
    """Store one binary half-sum per parity row."""
    lengths = [(v.bit_count() // 2).bit_length() for v in checks]
    count = n + sum(lengths)

    def equations():
        # All observed right signs equal the first. Auxiliary left and
        # right signs coincide, leaving one binary digit at each Z.
        row = [0] * (2 * count)
        row[0] = 1 - n
        for i in range(1, n):
            row[2 * i] = 1
        yield row
        for i in range(n, count):
            row = [0] * (2 * count)
            row[2 * i : 2 * i + 2] = [1, -1]
            yield row
        aux = n
        for v, length in zip(checks, lengths, strict=True):
            row = [0] * (2 * count)
            for j in range(n):
                row[2 * j + 1] = -((v >> j) & 1)
            for j in range(length):
                row[2 * aux] = 2 << j
                aux += 1
            row[0] = -sum(row) - 2 * ((v & offset).bit_count() & 1)
            yield row

    return pack(equations(), 2 * count)


def compile_affine(table):
    if not isinstance(table, dict) or set(table) != {"offset", "generators"}:
        raise ValueError("expected offset and generators")
    base = table["offset"]
    gens = table["generators"]
    if (
        not isinstance(base, str)
        or len(base) < 2
        or not isinstance(gens, list)
        or any(
            not isinstance(w, str) or len(w) != len(base) or set(w) - {"0", "1"}
            for w in [base, *gens]
        )
    ):
        raise ValueError("use binary strings of one width, at least two")
    n = len(base)
    offset = int(base[::-1], 2)
    rows = null_basis([int(w[::-1], 2) for w in gens], n)
    checks = short_checks(rows, n)
    if checks is None:
        coeffs = padded(rows, n, offset)
        return {
            "method": "binary-half-sums",
            "coefficients": coeffs,
            "forced_Z": len(coeffs) - n,
        }
    pairs = edge_choices(checks, n, offset)
    scores = [(n + 1) ** j for j in range(len(checks))] + [0]
    return {
        "method": "Euler",
        "checks": [bits(row, n) for row in checks],
        "edges": pairs,
        "coefficients": edge_coefficients(pairs, scores),
        "forced_Z": 0,
    }


def for_json(result):
    pairs = result["coefficients"]
    if any(x.bit_length() > 2000 for pair in pairs for x in pair):
        return {
            **result,
            "coefficient_encoding": "hex",
            "coefficients": [[hex(x) for x in pair] for pair in pairs],
        }
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--input", type=Path)
    group.add_argument("--simplex", type=int)
    parser.add_argument(
        "--large",
        action="store_true",
        help="allow explicit simplex expansions above 2048 sites (quadratic or larger output)",
    )
    args = parser.parse_args()
    try:
        if args.simplex is not None:
            if args.simplex >= 12 and not args.large:
                parser.error(
                    "this requests at least 4095 sites and very large coefficients. Use --large to expand explicitly"
                )
            result = {
                "method": "simplex",
                "coefficients": simplex(args.simplex),
                "forced_Z": 0,
            }
        else:
            result = compile_affine(json.loads(args.input.read_text(encoding="utf8")))
        print(json.dumps(for_json(result), indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))
