"""Compile a binary table via a set of Walsh frequencies.

A pair of frequencies reports their binary sum. Tetrads enforce all
other affine dependencies. Match independent tetrads to output sites
to avoid extra signs. Remaining relations use visible constant sites
first, then one additional fixed-Z pair per unmatched relation.
A plan is optimal for the supplied frequency set in this matching
model, without a claim of minimum length among all constructions.
"""

import argparse
import json
from collections import defaultdict, deque
from itertools import combinations
from math import gcd
from pathlib import Path

from affine_ring_closure import for_json
from contact_codes import basis, bits, transpose
from label_completion import indices


def circuit(labels, k):
    """Build a dictionary by tabulating small input blocks once."""
    nontrivial = {x for x in labels if x.bit_count() > 1}
    width = max(1, len(nontrivial).bit_length() - 1)
    known = {0, *(1 << i for i in range(k))}
    for x in sorted(nontrivial):
        pieces = []
        for i in range(0, k, width):
            part = x & (((1 << width) - 1) << i)
            if part:
                pieces.append(part)
                while part not in known:
                    known.add(part)
                    part &= part - 1
        prefix = pieces[0]
        for part in pieces[1:-1]:
            prefix ^= part
            known.add(prefix)
    return sorted(known)


def _reduce(v, pivots):
    combo = 0
    while v:
        key = v.bit_length() - 1
        if key not in pivots:
            break
        row, tag = pivots[key]
        v ^= row
        combo ^= tag
    return v, combo


def _insert(v, pivots, tag=0):
    rest, used = _reduce(v, pivots)
    if not rest:
        return False
    pivots[rest.bit_length() - 1] = rest, tag ^ used
    return True


def _directions(points):
    """Rows comparing each pair to a fixed pair of the same difference."""
    first = {}
    stars = defaultdict(list)
    for i, j in combinations(range(len(points)), 2):
        label = points[i] ^ points[j]
        pair = (1 << i) | (1 << j)
        if label in first:
            stars[label].append(first[label] ^ pair)
        else:
            first[label] = pair
    return first, stars


def _matching(labels, stars, target):
    """Maximum independent transversal by shortest exchange paths.

    For one direction the star spans all pair coincidences. In a
    dependent row the used bits are the exact sites that could release
    it by exchanging their current row.
    """
    candidates = [stars.get(x, ()) for x in labels]
    match = {}
    while len(match) < target:
        pivots = {}
        for i, row in match.items():
            if not _insert(row, pivots, 1 << i):
                raise ArithmeticError("dependent transversal")
        queue = deque(i for i, rows in enumerate(candidates) if rows and i not in match)
        parent = dict.fromkeys(queue)
        augmented = False
        while queue and not augmented:
            i = queue.popleft()
            for row in candidates[i]:
                rest, used = _reduce(row, pivots)
                if rest:
                    while True:
                        match[i] = row
                        if parent[i] is None:
                            break
                        i, row = parent[i]
                    augmented = True
                    break
                for j in indices(used):
                    if j not in parent:
                        parent[j] = i, row
                        queue.append(j)
        if not augmented:
            break
    return match


def _basis(labels, points, k):
    first, stars = _directions(points)
    if any(x and x not in first for x in labels):
        raise ValueError("a visible label is missing from the pair sums")
    target = len(points) - k - 1
    matched = _matching(labels, stars, target)
    pivots = {}
    for r in matched.values():
        _insert(r, pivots, 1)
    extra = []
    for rows in stars.values():
        if len(pivots) == target:
            break
        for row in rows:
            if _insert(row, pivots, 1):
                extra.append(row)
    if len(pivots) != target:
        raise ValueError("tetrads do not span the affine dependencies")
    colour = 0
    for i, (v, b) in sorted(pivots.items()):
        colour |= (b ^ ((colour & v).bit_count() & 1)) << i
    slots = []
    for j, x in enumerate(labels):
        if not x and extra:
            slots.append(list(indices(extra.pop())))
            continue
        if j not in matched:
            slots.append(list(indices(first[x])) if x else [0, 0])
            continue
        a, b = list(indices(first[x]))
        c, d = list(indices(matched[j] ^ first[x]))
        if (colour & first[x]).bit_count() != 1:
            a, b, c, d = c, d, a, b
        # In switched coordinates each of these rows is a difference.
        slots.append([a, b, c, d])
    # A helper row has an odd number of negative signs. In switched
    # coordinates it has two of each sign, even with no singleton pins.
    for r in extra:
        slots.append(list(indices(r)))
    return colour, slots


def _primitive(row):
    row = {j: v for j, v in row.items() if v}
    d = gcd(*row.values())
    return {j: v // d for j, v in row.items()} if d > 1 else row


def _add(row, items, sign=1):
    for j, a in items:
        row[j] = row.get(j, 0) + sign * a


def _helper(slot, colour):
    return [
        (j, (-1 if colour >> j & 1 else 1) * (1 if pos < 2 else -1))
        for pos, j in enumerate(slot)
    ]


def _rows(helpers, slots, colour):
    # Negative indices are real vertex variables. Nonnegative indices
    # are the two internal signs per site. Each row must sum to zero.
    for i, slot in enumerate(slots):
        s, t = 2 * i, 2 * i + 1
        if i in helpers:
            yield {s: -2, **{-1 - j: a for j, a in _helper(slot, colour)}}
            yield {s: 1, t: -1}
        elif len(slot) == 2:
            a, b = slot
            yield {-1 - a: 1, s: -1}
            yield {-1 - b: 1, t: -1}
        else:
            a, b, c, d = slot
            yield {-1 - a: 1, -1 - b: 1, s: -1, t: -1}
            yield {-1 - c: 1, -1 - d: -1, s: -1, t: 1}


def _pack(helpers, slots, colour, offset):
    """Eliminate vertex coordinates by exact fraction-free row operations."""
    pivots = {}
    coeffs = [0] * (2 * len(slots))
    place = 1
    radices = []
    for row in _rows(helpers, slots, colour):
        while row and (j := min(row)) < 0:
            if j not in pivots:
                pivots[j] = row
                break
            p = pivots[j]
            factor = row[j]
            row = {h: a * p[j] for h, a in row.items()}
            _add(row, p.items(), -factor)
            row = _primitive(row)
        else:
            if not row:
                continue
            size = sum(map(abs, row.values()))
            if size % 2:
                raise ArithmeticError("odd residual in a feasible system")
            for h, x in row.items():
                coeffs[h] += place * x
            radices.append(1 + size // 2)
            place *= radices[-1]
    for i in indices(offset):
        coeffs[2 * i + 1] *= -1
    return list(zip(coeffs[::2], coeffs[1::2], strict=True)), radices


def build(labels, k, offset=0, *, frequencies=None, max_sites=None):
    """Use nonnegative k-bit integer labels. Bit 0 is the first input."""
    labels = tuple(labels)
    n = len(labels)
    if (
        type(k) is not int
        or not 0 <= k <= n
        or n < 2
        or type(offset) is not int
        or not 0 <= offset < 1 << n
        or any(type(x) is not int or not 0 <= x < 1 << k for x in labels)
        or len(basis(labels)) != k
    ):
        raise ValueError("expected spanning k-bit labels and an n-bit offset")
    if max_sites is not None and n > max_sites:
        raise ValueError("input exceeds site limit")
    if frequencies is None:
        points = circuit(labels, k)
    else:
        points = list(frequencies)
        if (
            not points
            or any(type(x) is not int or not 0 <= x < 1 << k for x in points)
            or len(points) != len(set(points))
        ):
            raise ValueError("expected distinct k-bit frequencies")
        points.sort()
    if max_sites is not None and len(points) > max_sites:
        raise ValueError("dictionary exceeds limit, use --large")
    colour, slots = _basis(labels, points, k)
    if max_sites is not None and len(slots) > max_sites:
        raise ValueError("output exceeds site limit, use --large")
    helpers = {
        i
        for i, slot in enumerate(slots)
        if len(slot) == 4 and (i >= n or not labels[i])
    }
    coeffs, radices = _pack(helpers, slots, colour, offset)
    return {
        "labels": labels,
        "offset": bits(offset, n),
        "frequencies": points,
        "switches": bits(colour, len(points)),
        "slots": slots,
        "matched": sum(len(slot) == 4 for slot in slots) - len(helpers),
        "helpers": sorted(helpers),
        "forced_Z": len(slots) - n,
        "radices": radices,
        "coefficients": coeffs,
    }


def witness(plan, u):
    """Produce a sign selection with at most four Walsh coefficients per arm."""
    k = len(basis(plan["labels"]))
    if type(u) is not int or not 0 <= u < 1 << k:
        raise ValueError("choose a k-bit input")
    colour = int(plan["switches"][::-1], 2)
    v = [(-1 if (x & u).bit_count() % 2 else 1) for x in plan["frequencies"]]
    n = len(plan["labels"])
    helpers = set(plan["helpers"])
    out = []
    for i, slot in enumerate(plan["slots"]):
        if i in helpers:
            s = t = sum(c * v[j] for j, c in _helper(slot, colour)) // 2
        elif len(slot) == 2:
            s, t = (v[j] for j in slot)
        else:
            a, b, c, d = (v[j] for j in slot)
            s = (a + b + c - d) // 2
            t = (a + b - c + d) // 2
        if i < n and plan["offset"][i] == "1":
            t = -t
        out.append((s, t))
    return out


def compile_table(data, *, max_sites=None):
    """Generators are independent, in the input basis of any supplied points."""
    if not isinstance(data, dict) or set(data) not in (
        {"offset", "generators"},
        {"offset", "generators", "frequencies"},
    ):
        raise ValueError("expected offset, generators and optionally frequencies")
    base = data["offset"]
    gens = data["generators"]
    if (
        not isinstance(base, str)
        or not isinstance(gens, list)
        or any(
            not isinstance(w, str) or len(w) != len(base) or set(w) - {"0", "1"}
            for w in [base, *gens]
        )
        or ("frequencies" in data and not isinstance(data["frequencies"], list))
    ):
        raise ValueError("expected equal-width binary strings and a frequency list")
    n = len(base)
    if max_sites is not None and n > max_sites:
        raise ValueError("input exceeds site limit")
    rows = tuple(int(w[::-1], 2) for w in gens) if n else ()
    if len(rows) != len(basis(rows)):
        raise ValueError("supply independent generators in the frequency basis")
    return build(
        transpose(rows, n),
        len(rows),
        int(base[::-1] or "0", 2),
        frequencies=data.get("frequencies"),
        max_sites=max_sites,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--affine", type=Path, required=True)
    parser.add_argument("--input-bits", help="one bit per generator, first bit at left")
    parser.add_argument(
        "--large", action="store_true", help="lift 512-site and dictionary limits"
    )
    args = parser.parse_args()
    try:
        data = json.loads(args.affine.read_text(encoding="utf-8"))
        result = compile_table(data, max_sites=None if args.large else 512)
        w = args.input_bits
        if w is not None:
            if len(w) != len(data["generators"]) or set(w) - {"0", "1"}:
                raise ValueError("expected one bit per generator")
            signs = witness(result, int(w[::-1] or "0", 2))
            result.update(
                inputs=w, signs=signs, word="".join("ZE"[a != b] for a, b in signs)
            )
        print(json.dumps(for_json(result), indent=2))
    except (OSError, ValueError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
