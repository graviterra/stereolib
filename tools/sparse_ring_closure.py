"""Compile parity equations on a projected ring with disjoint balancing signs.

Generator JSON uses binary strings "generators" and "offset". Check JSON
uses integer "rows", integer "columns" and optional integer "syndrome".
Low bit first. Use --word to produce a lift with private sets. The default
also tries other ring compilers, which may use extra Z sites.
"""

import argparse
import json
from collections import deque
from pathlib import Path

import balanced_ring_closure
import extended_ring_closure
from affine_ring_closure import (
    edge_choices,
    edge_coefficients,
    for_json,
    null_basis,
    pack,
)
from contact_codes import basis, bits, span, transpose
from label_completion import complete, indices, short_basis


def _gray(directions, start=0):
    x = start
    yield x
    for i in range(1, 1 << len(directions)):
        x ^= directions[(i & -i).bit_length() - 1]
        yield x


def walk_checks(labels, order):
    """Compare consecutive increments for each direction along a path from zero."""
    labels, order = tuple(labels), tuple(order)
    if sorted(order) != list(range(len(labels))):
        raise ValueError("walk must visit each site once")
    last = {}
    x = prev = 0
    rows = []
    for j in order:
        step = x ^ labels[j]
        pair = prev | (1 << j)
        if not step:
            rows.append(pair)
        elif step in last:
            rows.append(pair ^ last[step])
        if step:
            last[step] = pair
        prev = 1 << j
        x = labels[j]
    if len(basis(last)) != len(last):
        raise ValueError("dependent step directions")
    return tuple(rows)


def flag_order(labels):
    """Recover a full flag in any basis and walk it by reflected Gray code."""
    labels = tuple(labels)
    k = len(basis(labels))
    points = set(labels) | {0}
    if len(points) * 2 <= 1 << k or any(h < 0 or h >= 1 << k for h in points):
        return None
    missing = set(range(1 << k)) - points
    outer = basis(missing)
    if len(outer) != k - 1:
        return None
    hyper = set(span(outer))
    inside = points & hyper
    small = basis(inside)
    if 1 << len(small) != len(inside):
        return None
    directions = list(small)
    for x in outer:
        if len(basis([*directions, x])) > len(directions):
            directions.append(x)
    path = [*_gray(small), *_gray(directions, min(points - hyper))]
    positions = {}
    for j, x in enumerate(labels):
        positions.setdefault(x, []).append(j)
    return [j for x in path for j in positions.get(x, ())]


def _walk(labels, order, offset):
    checks = walk_checks(labels, order)
    n = len(labels)
    pairs = edge_choices(checks, n, offset)
    coeffs = edge_coefficients(pairs, [(n + 1) ** i for i in range(len(checks))] + [0])
    return {
        "method": "walk",
        "order": order,
        "edges": pairs,
        "checks": [bits(h, n) for h in checks],
        "coefficients": coeffs,
        "forced_Z": 0,
    }


def allocation(checks, n, *, single=False):
    """Assign each row all but two of its sites, with no reuse.

    An odd private-set size requires a free site for the common sign.
    Iterative alternating paths avoid a recursion limit on long circuits.
    """
    checks = tuple(checks)
    if any(type(h) is not int or not 0 <= h < 1 << n for h in checks):
        raise ValueError("expected checks on n sites")
    demands = [max(0, h.bit_count() - 2) for h in checks]
    if single:
        demands = [1] * len(checks)
    need = any(f % 2 for f in demands)
    if sum(demands) + need > n:
        return None
    choices = [tuple(indices(h)) for h in checks]
    owner = {}
    for i, f in enumerate(demands):
        for _ in range(f):
            via = {i: None}
            queue = deque([i])
            end = None
            while queue and end is None:
                row = queue.popleft()
                for site in choices[row]:
                    other = owner.get(site)
                    if other is None:
                        end = row, site
                        break
                    if other not in via:
                        via[other] = row, site
                        queue.append(other)
            if end is None:
                return None
            while end is not None:
                row, site = end
                owner[site] = row
                end = via[row]
    private = [[] for _ in checks]
    for site, i in sorted(owner.items()):
        private[i].append(site)
    anchor = next(j for j in range(n) if j not in owner) if need else None
    return private, anchor


def _equation(n, row, anchor):
    eq = [0] * (2 * n)
    for j in row["private"]:
        eq[2 * j] = eq[2 * j + 1] = 1
    odd = len(row["private"]) % 2
    for i, j in enumerate(row["ends"]):
        sign = -1 if i == 0 or odd else 1
        eq[2 * j] += sign
        eq[2 * j + 1] -= sign
    if odd:
        eq[2 * anchor] += 2
    return eq


def _direct(checks, n, offset):
    result = allocation(checks, n)
    if result is None:
        return None
    private, anchor = result
    rows = [
        {"private": group, "ends": sorted(set(indices(h)) - set(group))}
        for h, group in zip(checks, private, strict=True)
    ]
    pairs = pack((_equation(n, row, anchor) for row in rows), 2 * n)
    return {
        "method": "private",
        "offset": bits(offset, n),
        "anchor": anchor,
        "equations": rows,
        "coefficients": [
            (a, -b if offset >> j & 1 else b) for j, (a, b) in enumerate(pairs)
        ],
        "forced_Z": 0,
    }


def _reduced_equation(n, rows, row, anchor):
    """Twice U_p + sum D - g, after substitution of every virtual D."""
    eq = [0] * (2 * n)
    eq[2 * anchor] = -2
    p = row["site"]
    eq[2 * p] = eq[2 * p + 1] = 1
    for i in row["ends"]:
        sign = 1
        while i >= n:
            # Defining equation gives D_i = g - U_y - D_z.
            definition = rows[i - n]
            y = definition["site"]
            (z,) = (j for j in definition["ends"] if j != i)
            eq[2 * anchor] += 2 * sign
            eq[2 * y] -= sign
            eq[2 * y + 1] -= sign
            i, sign = z, -sign
        eq[2 * i] += sign
        eq[2 * i + 1] -= sign
    return eq


def virtual_closure(labels, offset=0, added=None):
    """Complete triples, match real sites, then remove all added labels."""
    labels = tuple(labels)
    n = len(labels)
    if any(type(x) is not int or x < 0 for x in labels):
        raise ValueError("expected nonnegative integer labels")
    k = len(basis(labels))
    if (
        n < 2
        or any(type(x) is not int or not 0 <= x < 1 << k for x in labels)
        or not 0 <= offset < 1 << n
    ):
        raise ValueError("expected spanning k-bit labels and an n-bit offset")
    reps = {x: i for i, x in enumerate(labels) if x}
    if added is None:
        added = complete(set(labels) | {0}, k)
    added = tuple(added)
    if (
        any(type(x) is not int or not 0 < x < 1 << k or x in reps for x in added)
        or len(basis(added)) != len(added)
        or len(added) >= k
    ):
        raise ValueError("expected fewer than k independent missing labels")
    physical = tuple(reps)
    prefix = []
    for i, v in enumerate(added, n):
        y = next((x for x in physical if x ^ v in reps), None)
        if y is None:
            raise ValueError("definition requires one real and one earlier label")
        prefix.append((1 << i) | (1 << reps[y]) | (1 << reps[y ^ v]))
        reps[v] = i
    checks = short_basis(labels + added, 3, prefix=prefix)
    if len(checks) != n + len(added) - k:
        raise ValueError("the augmented checks are not generated by triples")
    real = [h & ((1 << n) - 1) for h in checks]
    result = allocation(real, n, single=True)
    if result is None:
        raise ArithmeticError("expected independent physical restrictions")
    private, anchor = result
    rows = [
        {"site": p, "ends": list(indices(h ^ (1 << p)))}
        for h, (p,) in zip(checks, private, strict=True)
    ]
    eqs = (_reduced_equation(n, rows, row, anchor) for row in rows[len(added) :])
    coeffs = pack(eqs, 2 * n)
    return {
        "method": "virtual",
        "offset": bits(offset, n),
        "anchor": anchor,
        "labels": labels,
        "added": added,
        "equations": rows,
        "forced_Z": 0,
        "coefficients": [
            (a, -b if offset >> j & 1 else b) for j, (a, b) in enumerate(coeffs)
        ],
    }


def _virtual_signs(result, d):
    n = len(d)
    for i in range(len(result["added"])):
        row = result["equations"][i]
        (z,) = (j for j in row["ends"] if j != n + i)
        d.append(d[row["site"]] ^ d[z])
    signs = [1] * n
    for row in result["equations"]:
        j = row["site"]
        u = 1 - sum(d[i] for i in row["ends"])
        if abs(u) + d[j] != 1:
            raise ValueError("word violates a parity check")
        signs[j] = u + d[j]
    return signs


def witness(result, word):
    """Construct signs for one E/Z word using the returned private sets."""
    if result["method"] not in ("private", "virtual"):
        raise ValueError("this witness requires the private-set construction")
    base = result["offset"]
    if not isinstance(word, str) or len(word) != len(base) or set(word) - {"Z", "E"}:
        raise ValueError("expected one E or Z per site")
    d = [int(c == "E") ^ int(b) for c, b in zip(word, base, strict=True)]
    if result["method"] == "virtual":
        signs = _virtual_signs(result, d)
        return [(s, s if c == "Z" else -s) for s, c in zip(signs, word, strict=True)]
    signs = [1] * len(word)
    for row in result["equations"]:
        free = [j for j in row["private"] if not d[j]]
        a, b = ([d[j] for j in row["ends"]] + [0, 0])[:2]
        target = a + b - 1 if len(row["private"]) % 2 else a - b
        if (len(free) - target) % 2:
            raise ValueError("word violates a parity check")
        for j in free[: (len(free) - target) // 2]:
            signs[j] = -1
    return [(s, s if c == "Z" else -s) for s, c in zip(signs, word, strict=True)]


def _compile(rows, offset, n, supplied=(), *, max_sites=None, private_only=False):
    standard = null_basis(rows, n)
    d = len(standard)
    for checks in (supplied, standard):
        if len(checks) == d:
            result = _direct(checks, n, offset)
            if result is not None:
                return result
    if not private_only and d >= 7:
        for checks in (supplied, standard):
            if len(checks) != d:
                continue
            columns = transpose(checks, n)
            syndrome = sum(
                ((h & offset).bit_count() % 2) << i for i, h in enumerate(checks)
            )
            if extended_ring_closure.recognize(columns, d, syndrome) is not None:
                _, coeffs = extended_ring_closure.build(columns, d, syndrome)
                return {
                    "method": "extended",
                    "rows": d,
                    "columns": columns,
                    "syndrome": syndrome,
                    "coefficients": coeffs,
                    "forced_Z": 0,
                }
    labels = transpose(rows, n)
    if not private_only and (order := flag_order(labels)) is not None:
        return _walk(labels, order, offset)
    short = short_basis(labels)
    if len(short) == d:
        result = _direct(short, n, offset)
        if result is not None:
            return result
    if len(rows) and 2 * len(set(labels) | {0}) >= 1 << len(rows):
        return virtual_closure(labels, offset)
    if private_only:
        raise ValueError("no matching found on the attempted check bases")
    return balanced_ring_closure.compile_table(
        {"offset": bits(offset, n), "generators": [bits(h, n) for h in rows]},
        max_sites=max_sites,
    )


def _limit(n, max_sites):
    if n < 2:
        raise ValueError("use at least two sites")
    if max_sites is not None and n > max_sites:
        raise ValueError("input exceeds the site limit, use --large")


def compile_table(data, *, max_sites=None, private_only=False):
    if not isinstance(data, dict) or set(data) != {"offset", "generators"}:
        raise ValueError("expected offset and generators")
    base, gens = data["offset"], data["generators"]
    if (
        not isinstance(base, str)
        or not isinstance(gens, list)
        or any(
            not isinstance(w, str) or len(w) != len(base) or set(w) - {"0", "1"}
            for w in [base, *gens]
        )
    ):
        raise ValueError("expected binary strings of one width")
    n = len(base)
    _limit(n, max_sites)
    rows = basis(int(w[::-1], 2) for w in gens)
    return _compile(
        rows, int(base[::-1], 2), n, max_sites=max_sites, private_only=private_only
    )


def compile_checks(data, *, max_sites=None, private_only=False):
    if not isinstance(data, dict) or set(data) - {"rows", "columns", "syndrome"}:
        raise ValueError("expected columns, rows and optional syndrome")
    d, columns, syndrome = (
        data.get("rows"),
        data.get("columns"),
        data.get("syndrome", 0),
    )
    if not isinstance(columns, list) or not columns:
        raise ValueError("expected a list of columns")
    n = len(columns)
    _limit(n, max_sites)
    if (
        type(d) is not int
        or not 0 <= d <= n
        or type(syndrome) is not int
        or not 0 <= syndrome < 1 << d
        or any(type(h) is not int or not 0 <= h < 1 << d for h in columns)
    ):
        raise ValueError("expected d-bit columns and syndrome with 0 <= d <= n")
    checks = transpose(columns, d)
    # Reduce the augmented rows with the syndrome in the lowest bit.
    aug = basis((h << 1) | ((syndrome >> j) & 1) for j, h in enumerate(checks))
    if len(aug) != d or 1 in aug:
        raise ValueError("expected independent checks")
    offset = sum(1 << (v.bit_length() - 2) for v in aug if v & 1)
    return _compile(
        null_basis(checks, n),
        offset,
        n,
        checks,
        max_sites=max_sites,
        private_only=private_only,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--affine", type=Path)
    group.add_argument("--checks", type=Path)
    parser.add_argument(
        "--large", action="store_true", help="allow outputs over 2048 sites"
    )
    parser.add_argument(
        "--private-only", action="store_true", help="disable fallback compilers"
    )
    parser.add_argument("--word", help="one E/Z reading, implies --private-only")
    args = parser.parse_args()
    try:
        solve = compile_table if args.affine else compile_checks
        data = json.loads((args.affine or args.checks).read_text(encoding="utf8"))
        result = solve(
            data,
            max_sites=None if args.large else 2048,
            private_only=args.private_only or args.word is not None,
        )
        if args.word is not None:
            result.update(word=args.word, signs=witness(result, args.word))
        print(json.dumps(for_json(result), indent=2))
    except (OSError, ValueError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
