"""Exact product correlations on a ring of independently exchangeable fork trees.

Each JSON array lists the cells around one ring. Each string lists one cell's
ordered attachments, e.g. ["Oo", "Ee", "EO"]. A letter denotes a parity
character on a height p-1 tree. O and E have the largest odd and even costs
at most p, respectively. Lowercase negates the character. At p=1 use O/o only.
The default compares with the spatial mirror (swap O and o). A ring reversal
reverses both cells and slots. Use --cyclic to exclude reversals.

Examples choose their own action. Export writes both normalized records and
SMILES with stated tetrahedra. Export size grows exponentially with p.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from cell_correlations import banks, example_eight, flip, reverse
from fork_correlations import parity_word, smiles
from odd_correlations import example_seven


def _check_p(p):
    if type(p) is not int or p < 1:
        raise ValueError("p must be a positive integer")


def _shape(cells, p):
    if not isinstance(cells, (tuple, list)) or not cells:
        raise ValueError("expected a nonempty array of cells")
    allowed = set("Oo" if p == 1 else "OoEe")
    if any(not isinstance(c, str) or not c or set(c) - allowed for c in cells):
        raise ValueError(f"cells must be nonempty strings over {sorted(allowed)}")
    if len({len(c) for c in cells}) != 1:
        raise ValueError("cells need the same number of slots")
    return len(cells), len(cells[0])


def mirror(cells):
    return [cell.translate(str.maketrans("Oo", "oO")) for cell in cells]


def _mul(a, b, limit):
    out = [0] * min(limit + 1, len(a) + len(b) - 1)
    for i, u in enumerate(a):
        if u:
            for j, v in enumerate(b[: len(out) - i]):
                out[i + j] += u * v
    return out


def _kernels(p, limit):
    """Normalized kernels for OO, Oo, EE, Ee, OE (mixed signs give the same).

    At a full-parity fork, straight and crossed matches exchange relative
    signs. Thus K± = (A+B ± z(A-B))/2 for the two daughter kernel squares
    A,B. With the root level omitted on both sides, the swap has no effect.
    With only one omission, each match uses one of each daughter kernel.
    """
    same, opposite = [1, 1], [1, -1]
    if p == 1:
        return same, opposite, [1], [1], [1]
    for depth in range(1, p):
        a = _mul(same, same, limit)
        b = _mul(opposite, opposite, limit)
        if depth == p - 1:
            mixed = _mul(same, opposite, limit)
        if len(a) <= limit:
            a.append(0)
            b.append(0)
        # The two polynomials agree modulo two at the leaf and the
        # recurrence preserves that congruence, so all halves are exact.
        mean = [(x + y) // 2 for x, y in zip(a, b, strict=True)]
        odd = [0] + [(x - y) // 2 for x, y in zip(a[:-1], b[:-1], strict=True)]
        same = [x + y for x, y in zip(mean, odd, strict=True)]
        opposite = [x - y for x, y in zip(mean, odd, strict=True)]
    if p % 2:
        return same, opposite, a, b, mixed
    return a, b, same, opposite, mixed


def _log_derivative(poly, limit):
    """Coefficients of z P'/P from P(0)=1."""
    out = [0]
    for k in range(1, limit + 1):
        value = k * poly[k] if k < len(poly) else 0
        out.append(
            value - sum(poly[j] * out[k - j] for j in range(1, min(k, len(poly))))
        )
    return out


def _product(counts, logs):
    """Recover the product of powers by summing logarithmic derivatives."""
    log = [
        sum(n * a for n, a in zip(counts, row, strict=True))
        for row in zip(*logs, strict=True)
    ]
    result = [1]
    for k in range(1, len(log)):
        total = sum(log[j] * result[k - j] for j in range(1, k + 1))
        value, remainder = divmod(total, k)
        if remainder:
            raise ArithmeticError("nonintegral character kernel")
        result.append(value)
    return result


def _masks(text):
    return (
        int(text.translate(str.maketrans("OoEe", "1100")), 2),
        int(text.translate(str.maketrans("OoEe", "0101")), 2),
    )


def _distance(v, outer):
    """Use bounded decimal conversions even for very high orders."""

    def decimal(n):
        chunks = []
        while n.bit_length() > 2000:
            n, rest = divmod(n, 10**600)
            chunks.append(f"{rest:0600d}")
        return str(n) + "".join(reversed(chunks))

    value = Fraction(v, outer)
    numerator = decimal(value.numerator)
    return (
        numerator
        if value.denominator == 1
        else numerator + "/" + decimal(value.denominator)
    )


def _alignments(left, right, cyclic):
    """Count placements by the five classes in _kernels, retaining multiplicity."""
    x, y = "".join(left), "".join(right)
    width = len(x)
    full = (1 << width) - 1
    odd, sign = _masks(x)
    counts = Counter()
    # Reverse the flattened record to reverse the slots as well as the cells.
    for text in (y,) if cyclic else (y, y[::-1]):
        other_odd, other_sign = _masks(text)
        for shift in range(0, width, len(left[0])):
            o = ((other_odd << shift) & full) | (other_odd >> (width - shift))
            s = ((other_sign << shift) & full) | (other_sign >> (width - shift))
            both_o, both_e = odd & o, full ^ (odd | o)
            diff = sign ^ s
            od, ed = (both_o & diff).bit_count(), (both_e & diff).bit_count()
            mixed = (odd ^ o).bit_count()
            counts[both_o.bit_count() - od, od, both_e.bit_count() - ed, ed, mixed] += 1
    return counts


def compare(left, right=None, *, p, cyclic=False):
    """Return every squared distance through the reconstruction bound."""
    _check_p(p)
    n, m = _shape(left, p)
    is_mirror = right is None
    if is_mirror:
        right = mirror(left)
    elif _shape(right, p) != (n, m):
        raise ValueError("ring shapes differ")
    sites = n * m * ((1 << p) - 1)
    limit = min(sites, 8 * p)
    outer = n if cyclic else 2 * n
    xy = _alignments(left, right, cyclic)
    matches = sum(v for (a, _, b, _, _), v in xy.items() if a + b == n * m)
    # Combine identical histograms before expanding any series.
    weights = _alignments(left, left, cyclic)
    weights.update(_alignments(right, right, cyclic))
    weights.subtract(xy)
    weights.subtract(xy)
    logs = [_log_derivative(k, limit) for k in _kernels(p, limit)]
    energy = [0] * (limit + 1)
    for counts, mult in weights.items():
        if mult:
            for k, v in enumerate(_product(counts, logs)):
                energy[k] += mult * v
    if energy[0] or any(v < 0 for v in energy) or (is_mirror and any(energy[::2])):
        raise ArithmeticError("invalid squared distances")
    first = next((k for k, v in enumerate(energy) if v), None)
    if (first is None) != bool(matches):
        raise ArithmeticError("distance disagrees with full character registration")
    return {
        "comparison": "mirror" if is_mirror else "pair",
        "action": "cyclic" if cyclic else "dihedral",
        "p": p,
        "cells": n,
        "slots_per_cell": m,
        "sites": sites,
        "outer_maps": outer,
        "matching_outer_maps": matches,
        "equivalent": bool(matches),
        "first_difference": first,
        "squared_distances": {
            k: _distance(v, outer) for k, v in enumerate(energy) if k
        },
    }


def leaf_word(letter, p):
    """Root is the high bit. The cheaper character omits just that bit."""
    _check_p(p)
    _shape([letter], p)
    if len(letter) != 1:
        raise ValueError("expected one character")
    full = (letter.upper() == "O") == bool(p % 2)
    word = parity_word(p - 1, (1 << (p - 1 if full else p - 2)) - 1)
    return word if letter.isupper() else flip(word)


def ring_smiles(cells, *, p, cyclic=False):
    _check_p(p)
    n, m = _shape(cells, p)
    if n * (1 + m + int(cyclic)) < 3:
        raise ValueError("a molecular ring needs at least three backbone atoms")
    branches = {c: smiles(leaf_word(c, p), ring=False)[2:] for c in set("".join(cells))}
    out = []
    for i, cell in enumerate(cells):
        out.append("C1" if not i else "C")
        if cyclic:
            out.append("C(F)(F)")
        for j, c in enumerate(cell):
            close = "1" if i == n - 1 and j == m - 1 else ""
            out.append(f"C{close}({branches[c]})")
    return "".join(out)


def _a(t, q, p):
    if t % 2:
        if p % 2:
            return "O" if t % 8 in (1, 3) else "o"
        return "E" if t % 8 in (1, 7) else "e"
    if t % q not in (1, q - 1):
        return "E"
    return "O" if (t % q == 1) ^ bool(t // 2 % 2) else "o"


EXAMPLES = ("cyclic", "dihedral", "seven", "eight", "four")


def example(name, p):
    """Return left cells, optional right cells, and the cyclic flag."""
    _check_p(p)
    alphabet = "Oo" if p % 2 else "Ee"

    def rows(words, palindrome=False):
        channels = words + words[::-1] if palindrome else words
        return [
            "".join(alphabet[int(x)] for x in col)
            for col in zip(*channels, strict=True)
        ]

    if name == "cyclic":
        left = rows(["001011"]) if p == 1 else [_a(t, 3, p) for t in range(24)]
        return left, None, True
    if name == "dihedral":
        if p == 1:
            raise ValueError("dihedral example needs p >= 2")
        left = []
        words = banks()[1]
        for t in range(2520):
            b, c = ("Ee"[int(w[t % 45])] for w in words)
            a = _a(t, 7, p)
            left.append(a + b + c + c + b + a)
        return left, None, False
    if name == "seven":
        if p % 2 == 0:
            raise ValueError("seven example needs odd p")
        word = example_seven()
        return rows([word, flip(word)]), None, False
    if name == "eight":
        x, y = example_eight()
        return rows(x, True), rows(y, True), False
    if name == "four":
        words = banks()[1]
        return rows(words), rows([reverse(w) for w in words]), True
    raise ValueError("unknown example")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--p", type=int, required=True, help="tree height plus one")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--left", type=Path, help="JSON array of cell strings")
    source.add_argument("--example", choices=EXAMPLES)
    parser.add_argument("--right", type=Path, help="second JSON array (default mirror)")
    parser.add_argument(
        "--cyclic", action="store_true", help="rotations only for --left"
    )
    parser.add_argument("--export", type=Path, help="new directory for both records")
    args = parser.parse_args()
    if args.example and (args.right or args.cyclic):
        parser.error("--right and --cyclic need --left")
    try:
        if args.example:
            left, right, cyclic = example(args.example, args.p)
        else:
            left = json.loads(args.left.read_text())
            right = json.loads(args.right.read_text()) if args.right else None
            if args.right and right is None:
                raise ValueError("expected a second array of cells")
            cyclic = args.cyclic
        report = compare(left, right, p=args.p, cyclic=cyclic)
        if args.export:
            args.export.mkdir(parents=True)
            for label, cells in (
                ("left", left),
                ("right", mirror(left) if right is None else right),
            ):
                smi = ring_smiles(cells, p=args.p, cyclic=cyclic)
                (args.export / f"{label}.smi").write_text(smi + "\n", encoding="ascii")
                (args.export / f"{label}.json").write_text(
                    json.dumps(cells) + "\n", encoding="ascii"
                )
        print(json.dumps(report, indent=2))
    except (ArithmeticError, OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
