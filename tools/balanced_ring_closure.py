"""Realize a class of affine parity tables by one signed ring equation.

A check column is a nonnegative d-bit integer. Add a top bit for even
parity. The construction uses sites with two or four set bits to balance
the rest. It covers all binary Hamming codes without extra sites.
The input mode requires full row rank. Up to six rows are unrestricted.
Higher ranks require all pairs and quadruples in the even extension.
A word is a string with one Z or E per column, in the order supplied.
All geometry and contact arguments are separate from this integer tool.
"""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from math import comb
from pathlib import Path

from affine_ring_closure import (
    avoid_heavy,
    compile_affine,
    edge_choices,
    edge_coefficients,
    for_json,
    null_basis,
    short_checks,
)
from contact_codes import basis, bits, transpose
from golay_ring_closure import build as golay_build
from golay_ring_closure import site_map
from rank_five_closure import rank_five_checks
from rank_six_closure import rank_six_checks
from signed_ring_flow import alternatives, boundary, endpoints, orient
from six_check_closure import build as six_build


def small_checks(columns, d, syndrome):
    """Reduce one absent five-bit vector or directly use up to four rows."""
    solutions = {0: 0}
    for i, h in enumerate(columns):
        if h not in solutions:
            solutions.update(
                {x ^ h: choice | (1 << i) for x, choice in solutions.items()}
            )
            if len(solutions) == 1 << d:
                break
    if len(solutions) != 1 << d:
        raise ValueError("columns must span all checks")
    checks = transpose(columns, d)
    if d == 5:
        checks = avoid_five(columns, checks)
    pairs = edge_choices(checks, len(columns), solutions[syndrome])
    scores = [(len(columns) + 1) ** j for j in range(d)] + [0]
    return [
        tuple(boundary(e) if e[0] != e[1] else () for e in pair) for pair in pairs
    ], edge_coefficients(pairs, scores)


def avoid_five(columns, checks):
    images = avoid_heavy(set(columns), 5)
    if images is None:
        raise ArithmeticError("expected a missing column")
    transformed = [0] * 5
    for mask, row in zip(images, checks, strict=True):
        for i in endpoints(mask):
            transformed[i] ^= row
    return transformed


def build(columns, d, syndrome=0):
    if (
        type(d) is not int
        or d < 1
        or not isinstance(columns, (list, tuple))
        or d > len(columns)
        or type(syndrome) is not int
        or not 0 <= syndrome < 1 << d
    ):
        raise ValueError("expected one or more rows and a d-bit syndrome")
    if len(columns) < 2 or any(
        type(x) is not int or not 0 <= x < 1 << d for x in columns
    ):
        raise ValueError("expected at least two sites in a sequence of d-bit columns")
    v = d + 1
    if d <= 4 or not has_reserve(columns, d):
        if d <= 5:
            return small_checks(columns, d, syndrome)
        if d == 6:
            return six_build(columns, syndrome)
        raise ValueError("need all pairs and quadruples after even extension")
    pairs = []
    adjust = syndrome
    for h in columns:
        support = endpoints(h | (h.bit_count() % 2) << d)
        pair = alternatives(support, v)
        pairs.append(pair)
        for i, _ in pair[0]:
            if i < d:
                adjust ^= 1 << i
    for j in endpoints(adjust):
        i = columns.index(1 << j)
        pairs[i] = pairs[i][::-1]
    base = len(columns) + 1
    scores = [base**j for j in range(d)] + [0]
    coeffs = []
    for pair in pairs:
        a, b = (sum(x * scores[i] for i, x in vector) for vector in pair)
        coeffs.append((a + b, a - b))
    return pairs, coeffs


def lift(columns, d, word, syndrome=0):
    """Return one exact choice of (right, left) signs for a specified word."""
    if not isinstance(word, str) or len(word) != len(columns) or set(word) - {"E", "Z"}:
        raise ValueError("need one E or Z per site")
    pairs, coeffs = build(columns, d, syndrome)
    residual = syndrome
    edges = {}
    heavy = {}
    for j, (h, letter, pair) in enumerate(zip(columns, word, pairs, strict=True)):
        if letter == "E":
            residual ^= h
        vector = pair[letter == "E"]
        if len(vector) == 2:
            edges[j] = tuple(i for i, _ in vector)
        else:
            heavy[j] = vector
    if residual:
        raise ValueError("word fails the parity checks")
    signs, demand = balance(heavy, d + 1)
    signs.update(zip(edges, orient(list(edges.values()), demand), strict=True))
    result = [
        (signs[i], signs[i] if letter == "Z" else -signs[i])
        for i, letter in enumerate(word)
    ]
    if sum(a * s + b * t for (a, b), (s, t) in zip(coeffs, result, strict=True)):
        raise ArithmeticError("orientation did not close")
    return result


def balance(heavy, v):
    groups = defaultdict(list)
    demand = [0] * v
    signs = {}
    for j, vector in heavy.items():
        groups[vector].append(j)
    rest = {}
    for vector, labels in groups.items():
        while len(labels) >= 2:
            signs[labels.pop()] = 1
            signs[labels.pop()] = -1
        if labels:
            rest[labels[0]] = vector
    if len(rest) <= 1:
        signs.update(dict.fromkeys(rest, 1))
    else:
        signs.update(round_vectors(rest, v))
    for j, vector in rest.items():
        for i, x in vector:
            demand[i] -= signs[j] * x
    return signs, demand


def relation(rest, labels):
    """One rational dependence among the indicated columns, or None."""
    pivots = {}
    for j in labels:
        coeff = {j: Fraction(1)}
        v = {i: Fraction(x) for i, x in rest[j]}
        while v:
            p = min(v)
            if p not in pivots:
                pivots[p] = (v, coeff)
                break
            row, comb = pivots[p]
            scale = v[p] / row[p]
            for target, source in ((v, row), (coeff, comb)):
                for i, y in source.items():
                    target[i] = target.get(i, 0) - scale * y
                    if not target[i]:
                        del target[i]
        else:
            return coeff
    return None


def fractional(rest, v):
    """Give all but at most v-1 columns signs without changing the zero sum."""
    x = {j: Fraction(0) for j in rest}
    free = list(x)
    while free:
        move = relation(rest, free[:v])
        if move is None:
            break
        step = min(
            ((1 if direction > 0 else -1) - x[j]) / direction
            for j, direction in move.items()
        )
        for j, direction in move.items():
            x[j] += step * direction
        free = [j for j in free if abs(x[j]) < 1]
    if len(free) >= v:
        raise ArithmeticError("fractional columns should be independent")
    return x, free


def failure_count(rest, v, probabilities):
    """Expected number of oversized rows under independent sign rounding."""
    laws = [{0: Fraction(1)} for _ in range(v)]
    for j, p in probabilities.items():
        for row, entry in rest[j]:
            new = defaultdict(Fraction)
            for total, weight in laws[row].items():
                if p:
                    new[total + entry] += p * weight
                if p < 1:
                    new[total - entry] += (1 - p) * weight
            laws[row] = new
    return sum(
        (p for law in laws for h, p in law.items() if abs(h) > (v + 1) // 2), Fraction()
    )


def round_vectors(rest, v):
    x, free = fractional(rest, v)
    p = {j: (1 + z) / 2 for j, z in x.items()}
    score = failure_count(rest, v, p)
    if score >= 1:
        raise ArithmeticError("rounding estimate violated")
    for j in free:
        p[j] = 0
        left = failure_count(rest, v, p)
        if left <= score:
            score = left
        else:
            p[j] = 1
            score = failure_count(rest, v, p)
    if score:
        raise ArithmeticError("no discrepancy-free rounding found within the bound")
    return {j: 1 if z else -1 for j, z in p.items()}


def path_checks(rows, n):
    """Shorten a rank-six code and redistribute one high-incidence column."""
    if len(rows) != 6 or n > 13:
        raise ValueError("expected a reduced rank-six basis of width at most 13")
    pivot = rows[0].bit_length() - 1
    lower = (1 << pivot) - 1
    reduced = [(x & lower) | ((x >> (pivot + 1)) << pivot) for x in rows[1:]]
    checks = []
    for x in rank_five_checks(reduced, n - 1):
        expanded = (x & lower) | ((x & ~lower) << 1)
        checks.append(expanded | (((expanded & rows[0]).bit_count() % 2) << pivot))
    selected = [i for i, h in enumerate(checks) if h >> pivot & 1]
    if len(selected) <= 4:
        return checks
    path = selected[: len(selected) - 3]
    if len(selected) == 7:
        triples = [x for x in transpose(checks, n) if x.bit_count() == 3]
        # At least one pair lies in at most one triple. Put its third
        # member, if any, between the pair in the path.
        for a, c in combinations(selected, 2):
            hits = [x for x in triples if x >> a & 1 and x >> c & 1]
            if len(hits) <= 1:
                break
        else:
            raise ArithmeticError("triple incidence bound failed")
        b = next(
            j for j in selected if j not in (a, c) and (not hits or hits[0] >> j & 1)
        )
        d = next(j for j in selected if j not in (a, b, c))
        path = [a, b, c, d]
    out = checks.copy()
    for i, j in pairwise(path):
        out[j] ^= checks[i]
    if any(x.bit_count() > 4 for x in transpose(out, n)):
        raise ArithmeticError("path failed to reduce the column loads")
    return out


def reserve_basis(checks, columns):
    """Recover a hidden pair-and-quadruple basis from overlap counts.

    On the exact configuration, translations by pairs have strictly
    larger overlap than translations by quadruples. Near that case
    the same counts can still identify the incident edges of a star.
    Only accept an invertible change with the full required support.
    """
    d = len(checks)
    v = d + 1
    required = comb(v, 2) + comb(v, 4)
    if d < 7 or len(columns) < required:
        return None
    points = set(columns) | {0}
    if len(points) <= required:
        return None
    # Compute each intersection once, ignoring repeats in the input.
    weights = {h: sum((z ^ h) in points for z in points) for h in points if h}
    pairs = set(sorted(weights, key=weights.get, reverse=True)[: comb(v, 2)])
    p = min(pairs)
    q = next((x for x in sorted(pairs) if p ^ x in pairs), None)
    if q is None:
        return None
    # Common neighbours of two meeting edges consist of the rest of
    # their star and the closing edge of one triangle.
    star = [p, q] + [
        x for x in sorted(pairs) if x != p ^ q and x ^ p in pairs and x ^ q in pairs
    ]
    if len(star) != d:
        return None
    pivots = {}
    for j, x in enumerate(star):
        y = 1 << j
        while x:
            i = x.bit_length() - 1
            if i not in pivots:
                pivots[i] = (x, y)
                break
            a, b = pivots[i]
            x ^= a
            y ^= b
        else:
            return None
    transformed = [0] * d
    for i, row in enumerate(checks):
        x = 1 << i
        while x:
            a, b = pivots[x.bit_length() - 1]
            x ^= a
            for j in endpoints(b):
                transformed[j] ^= row
    updated = transpose(transformed, len(columns))
    if has_reserve(updated, d):
        return transformed, updated
    return None


def compile_table(table, *, max_sites=None):
    """Accept the generator interface and retain its general fallback."""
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
    if max_sites is not None and n > max_sites:
        raise ValueError("input exceeds the site limit, use --large")
    offset = int(base[::-1], 2)
    rows = basis(int(w[::-1], 2) for w in gens)
    d = n - len(rows)
    mapping = site_map(n, rows)
    if mapping is not None:
        canonical_offset = sum(((offset >> i) & 1) << j for i, j in enumerate(mapping))
        coefficients = golay_build(n, canonical_offset)[1]
        return {
            "method": "Golay",
            "offset": base,
            "cyclic_positions": mapping,
            "coefficients": [coefficients[j] for j in mapping],
            "forced_Z": 0,
        }
    if len(rows) <= 5:
        checks = rank_five_checks(rows, n)
    elif len(rows) == 6 and n <= 13:
        checks = path_checks(rows, n)
    elif len(rows) == 6:
        checks = rank_six_checks(rows, n)
    else:
        standard = null_basis(rows, n)
        columns = transpose(standard, n)
        if d >= 7 and not has_reserve(columns, d):
            restored = reserve_basis(standard, columns)
            if restored is not None:
                standard, columns = restored
        if d == 6 or (d >= 5 and has_reserve(columns, d)):
            syndrome = sum(
                ((x & offset).bit_count() % 2) << j for j, x in enumerate(standard)
            )
            _, coeffs = build(columns, d, syndrome)
            return {
                "method": "balanced",
                "columns": columns,
                "rows": d,
                "syndrome": syndrome,
                "coefficients": coeffs,
                "forced_Z": 0,
            }
        if d == 5:
            checks = avoid_five(columns, standard)
        else:
            if max_sites is not None and short_checks(standard, n) is None:
                total = n + sum((h.bit_count() // 2).bit_length() for h in standard)
                if total > max_sites:
                    raise ValueError(
                        f"expanded output needs {total} sites, use --large"
                    )
            return compile_affine(table)
    pairs = edge_choices(checks, n, offset)
    coeffs = edge_coefficients(pairs, [(n + 1) ** i for i in range(d)] + [0])
    return {
        "method": "Euler",
        "checks": [bits(row, n) for row in checks],
        "edges": pairs,
        "coefficients": coeffs,
        "forced_Z": 0,
    }


def has_reserve(columns, d):
    v = d + 1
    if len(columns) < comb(v, 2) + comb(v, 4):
        return False
    present = set(columns)
    return all(
        sum(1 << x for x in choice if x < d) in present
        for k in (2, 4)
        for choice in combinations(range(v), k)
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument(
        "--affine",
        type=Path,
        help="JSON with offset and generators. Can fall back to forced Z on general inputs.",
    )
    group.add_argument(
        "--hamming",
        type=int,
        help="check rank d for all nonzero columns in increasing order",
    )
    group.add_argument(
        "--input",
        type=Path,
        help="JSON with rows (count), columns and optional integer syndrome",
    )
    parser.add_argument("--word", help="one E/Z word for a sign witness")
    parser.add_argument(
        "--large", action="store_true", help="permit explicit outputs above 2048 sites"
    )
    args = parser.parse_args()
    try:
        if args.affine is not None:
            if args.word is not None:
                parser.error("use --word with --hamming or --input")
            data = json.loads(args.affine.read_text(encoding="utf8"))
            limit = None if args.large else 2048
            print(json.dumps(for_json(compile_table(data, max_sites=limit)), indent=2))
            return
        if args.hamming is not None:
            d = args.hamming
            if d < 2:
                raise ValueError("use at least two checks")
            if d >= 12 and not args.large:
                raise ValueError("use --large to expand this many sites")
            columns = list(range(1, 1 << d))
            syndrome = 0
        else:
            data = json.loads(args.input.read_text(encoding="utf8"))
            if (
                not isinstance(data, dict)
                or set(data) - {"columns", "rows", "syndrome"}
                or not isinstance(data.get("columns"), list)
            ):
                raise ValueError(
                    "expected rows, columns (a list), and optional syndrome"
                )
            columns, d, syndrome = (
                data["columns"],
                data.get("rows"),
                data.get("syndrome", 0),
            )
            if len(columns) > 2048 and not args.large:
                raise ValueError("use --large to expand this many sites")
            if type(d) is not int or d > len(columns):
                raise ValueError(
                    "row count must be an integer no greater than the number of sites"
                )
        _, coeffs = build(columns, d, syndrome)
        result = {
            "rows": d,
            "columns": columns,
            "syndrome": syndrome,
            "dimension": len(columns) - d,
            "coefficients": coeffs,
            "forced_Z": 0,
        }
        if args.word is not None:
            result.update(word=args.word, signs=lift(columns, d, args.word, syndrome))
        print(json.dumps(for_json(result), indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
