"""Compile affine E/Z readings with shared binary sums and no extra sites.

Each physical site reads the difference of two binary evaluations. Groups
of physical sites also provide the signs needed by intermediate sums.
A failed search only means that no certificate was found by this method.
"""

import argparse
import json
from collections import defaultdict
from functools import reduce
from itertools import combinations, islice
from operator import xor
from pathlib import Path

from affine_ring_closure import for_json
from contact_codes import basis, bits, transpose
from label_completion import indices


class NoCertificate(ValueError):
    """The requested circuit did not have a suitable allocation."""


def _eliminate(rows):
    """Return pivot echelon form and a basis of row dependencies."""
    pivots = {}
    relations = []
    for i, value in enumerate(rows):
        mask = 1 << i
        while value:
            j = value.bit_length() - 1
            if j not in pivots:
                pivots[j] = value, mask
                break
            v, b = pivots[j]
            value ^= v
            mask ^= b
        if not value:
            relations.append(mask)
    return pivots, relations


def _quotient(pivots, m):
    """Residues of the m unit vectors modulo the pivot span."""
    units = []
    for i in range(m):
        if i in pivots:
            v = pivots[i][0] ^ (1 << i)
            units.append(reduce(xor, (units[j] for j in indices(v)), 0))
        else:
            units.append(1 << i)
    return units


def allocate(m, errors):
    """Permute the first m error vectors. At most one spare is needed.

    The resulting unit rows XOR their assigned errors have full rank.
    A deficient span is enlarged by swapping two assigned errors whose
    rows have different dependence coefficients and different residues.
    """
    errors = tuple(errors)
    if (
        type(m) is not int
        or m < 0
        or any(type(e) is not int or not 0 <= e < 1 << m for e in errors)
    ):
        raise ValueError("expected binary error vectors in dimension m")
    if len(errors) < m:
        raise NoCertificate("too few disjoint dependencies")
    perm = list(range(m))
    while True:
        rows = [(1 << i) ^ errors[j] for i, j in enumerate(perm)]
        pivots, relations = _eliminate(rows)
        if not relations:
            return [[j] for j in perm]
        residues = _quotient(pivots, m)
        full = (1 << m) - 1
        rel = next((r for r in relations if r != full), None)
        if rel is not None and len(set(residues)) > 1:
            i = next(indices(rel))
            j = next(indices(full ^ rel))
            if residues[i] == residues[j]:
                h = next(h for h, r in enumerate(residues) if r != residues[i])
                if rel >> h & 1:
                    i = h
                else:
                    j = h
            perm[i], perm[j] = perm[j], perm[i]
            continue
        if len(errors) == m:
            raise NoCertificate("the allocation needs a spare dependency")
        # The quotient now has dimension one. The selected dependent
        # row can be removed without shrinking the current span.
        i = next(j for j in indices(relations[0]) if residues[j])
        result = [[j] for j in perm]
        spare = reduce(xor, (residues[j] for j in indices(errors[m])), 0)
        result[i] = [perm[i], m] if spare else [m]
        return result


def _collision(labels, available, width):
    seen = {}
    choices = combinations(available, width)
    # Limit the collision table on speculative searches outside the
    # short-block guarantee. Linear elimination still finds a dependency.
    if width > 1 and len(labels) ** 13 < 1100**13 * (
        1 << (6 * max(labels).bit_length())
    ):
        choices = islice(choices, 150_000)
    for positions in choices:
        x = reduce(xor, (labels[j] for j in positions), 0)
        if x in seen:
            return sorted(set(positions) ^ set(seen[x]))
        seen[x] = positions
    return None


def _dependency(labels, available):
    """Produce a dependency of any size without enumerating subsets."""
    pivots = {}
    for i in available:
        v = labels[i]
        mask = 1 << i
        while v:
            j = v.bit_length() - 1
            if j not in pivots:
                pivots[j] = v, mask
                break
            a, b = pivots[j]
            v ^= a
            mask ^= b
        if v == 0:
            return list(indices(mask))
    return None


def groups(labels, anchor, count):
    """Disjoint zero sums, trying short ones before the general fallback."""
    available = [j for j in range(len(labels)) if j != anchor]
    out = []
    width = 1
    # Beyond the proved size range the alphabet can be exponentially
    # larger than the input. Avoid expensive collision searches there.
    max_width = 3 if max(labels).bit_length() <= 3 * len(labels).bit_length() else 1
    while len(out) < count:
        group = None
        while width <= max_width:
            group = _collision(labels, available, width)
            if group:
                break
            width += 1
        if group is None:
            group = _dependency(labels, available)
        if group is None:
            break
        out.append(group)
        used = set(group)
        available = [j for j in available if j not in used]
    return out


def _blocks(width, count):
    return [(j * width // count, (j + 1) * width // count) for j in range(count)]


def _parts(x, width, count):
    return tuple(x & ((1 << b) - (1 << a)) for a, b in _blocks(width, count))


def decomposition(labels, k, batch=None):
    """Write labels as pair sums using complementary halves or coset batches."""
    labels = tuple(labels)
    if batch is None:
        # A two-bit label is already the difference of two inputs.
        return [
            (x & -x, x ^ (x & -x)) if x.bit_count() <= 2 else _parts(x, k, 2)
            for x in labels
        ]
    if type(batch) is not int or batch < 2 or batch > max(k, 7):
        raise ValueError("batch size must be between 2 and max(k,7)")
    r = k * batch // (2 * batch - 1)
    by_coset = defaultdict(list)
    for x in sorted(set(labels)):
        by_coset[(x >> r) << r].append(x)
    pairs = {}
    for top, pts in by_coset.items():
        for i in range(0, len(pts), batch):
            block = pts[i : i + batch]
            centre = top | sum(_parts(x, r, batch)[j] for j, x in enumerate(block))
            for x in block:
                pairs[x] = (centre, x ^ centre)
    return [pairs[x] for x in labels]


def _gates(pairs, pivots, k):
    """Prepare the three smaller coordinate dictionaries before the top sums."""
    known = {0, *(1 << j for j in range(k))}
    steps = {}

    for i, pair in enumerate(pairs):
        if i in pivots:
            continue
        stack = list(reversed(pair))
        while stack:
            x = stack[-1]
            if x in known:
                stack.pop()
                continue
            parts = tuple(a for a in _parts(x, k, 3) if a)
            if len(parts) == 1:
                bit = x & -x
                parts = (bit, x ^ bit)
            missing = [a for a in parts if a not in known]
            if missing:
                stack.extend(reversed(missing))
            else:
                steps[x] = parts
                known.add(x)
                stack.pop()
    return steps


def _add(row, term, sign=1):
    for i, x in term.items():
        row[i] = row.get(i, 0) + sign * x


def _pack(n, anchor, pivots, pairs, gates, flips, offset):
    """Substitute the gate equations, then pack the remaining sparse rows.

    Internal variables use the flipped word. All forms are doubled, so
    D_i and U_i have coefficients (1,−1) and (1,1) respectively.
    """
    g = {2 * anchor: 2}

    def diff(j):
        return {2 * j: 1, 2 * j + 1: -1}

    potentials = {0: {}}
    for i, site in enumerate(pivots):
        f = diff(site)
        if site in flips:
            _add(f, g)
        potentials[1 << i] = f
    for label, args, block in gates:
        f = {2 * anchor: -2}
        for a in args:
            _add(f, potentials[a])
        for j in block:
            _add(f, {2 * j: 1, 2 * j + 1: 1}, -1)
        potentials[label] = f

    coeffs = [0] * (2 * n)
    place = 1
    bases = []
    fixed = set(pivots)
    for i, (x, y) in enumerate(pairs):
        if i in fixed:
            continue
        # For a flip, D_i=p_x+p_y-g. Otherwise D_i=p_x-p_y.
        row = diff(i)
        _add(row, potentials[x], -1)
        _add(row, potentials[y], -1 if i in flips else 1)
        if i in flips:
            _add(row, g)
        size = sum(map(abs, row.values()))
        if size % 2:
            raise ArithmeticError("unexpected odd sign equation")
        for j, value in row.items():
            coeffs[j] += place * value
        bases.append(size // 2 + 1)
        place *= bases[-1]
    for i in range(n):
        if (i in flips) ^ ((offset >> i) & 1):
            coeffs[2 * i + 1] *= -1
    return list(zip(coeffs[::2], coeffs[1::2], strict=True)), bases


def _compile(labels, offset, k, pivots, pairs, method):
    n = len(labels)
    anchor = pivots[0]
    fixed = set(pivots)
    steps = _gates(pairs, fixed, k)
    m = len(steps)
    if m >= n:
        raise NoCertificate("not enough sites to allocate gates")
    # Express every possible potential error in the basis of gate errors.
    transfer = {0: 0, **{1 << j: 0 for j in range(k)}}
    for j, (z, args) in enumerate(steps.items()):
        transfer[z] = reduce(xor, (transfer[a] for a in args), 1 << j)
    effects = [
        0 if i in fixed else transfer[x] ^ transfer[y] for i, (x, y) in enumerate(pairs)
    ]
    pool = groups(labels, anchor, m + 1) if m else []
    errors = [reduce(xor, (effects[i] for i in block), 0) for block in pool]
    chosen = allocate(m, errors)
    gates = []
    flips = set()
    for (z, args), selection in zip(steps.items(), chosen, strict=True):
        block = sorted(i for j in selection for i in pool[j])
        if len(block) % 2 == 0:
            flips.add(block[0])
        gates.append((z, args, block))
    coefficients, radices = _pack(n, anchor, pivots, pairs, gates, flips, offset)
    return {
        "method": method,
        "labels": labels,
        "offset": bits(offset, n),
        "pivots": pivots,
        "pairs": pairs,
        "gates": gates,
        "flips": sorted(flips),
        "radices": radices,
        "coefficients": coefficients,
        "forced_Z": 0,
    }


def build(labels, k, offset=0, *, batch=None):
    """Build directly from k-bit labels including all k units. Bit zero first."""
    labels = tuple(labels)
    n = len(labels)
    if (
        type(k) is not int
        or not 1 <= k <= n
        or n < 2
        or type(offset) is not int
        or not 0 <= offset < 1 << n
        or any(type(x) is not int or not 0 <= x < 1 << k for x in labels)
    ):
        raise ValueError("expected k-bit integer labels and an n-bit offset")
    pos = {x: i for i, x in enumerate(labels)}
    if any(1 << j not in pos for j in range(k)):
        raise ValueError("represent the labels in an information basis first")
    pivots = [pos[1 << j] for j in range(k)]
    trials = (None, 7) if batch is None else (batch,)
    for width in trials:
        pairs = decomposition(labels, k, width)
        for j in pivots:
            pairs[j] = (labels[j], 0)
        try:
            return _compile(
                labels,
                offset,
                k,
                pivots,
                pairs,
                "halves" if width is None else f"batch-{width}",
            )
        except NoCertificate:
            continue
    raise NoCertificate("no direct assignment found for the attempted dictionaries")


def compile_table(data, *, max_sites=None, batch=None):
    if not isinstance(data, dict) or set(data) != {"offset", "generators"}:
        raise ValueError("expected offset and generators")
    base, gens = data["offset"], data["generators"]
    if (
        not isinstance(base, str)
        or not isinstance(gens, list)
        or len(base) < 2
        or any(
            not isinstance(w, str) or len(w) != len(base) or set(w) - {"0", "1"}
            for w in [base, *gens]
        )
    ):
        raise ValueError("expected binary strings of one width, at least two")
    n = len(base)
    if max_sites is not None and n > max_sites:
        raise ValueError("site count exceeds limit, use --large")
    rows = basis(int(w[::-1], 2) for w in gens)
    if not rows:
        raise ValueError("this construction needs at least one independent input")
    return build(transpose(rows, n), len(rows), int(base[::-1], 2), batch=batch)


def witness(result, word):
    """Lift one E/Z word. Expects the plan returned by this compiler."""
    labels = result["labels"]
    n = len(labels)
    if not isinstance(word, str) or len(word) != n or set(word) - {"E", "Z"}:
        raise ValueError("expected one E or Z per site")
    w = [int(c == "E") ^ int(b) for c, b in zip(word, result["offset"], strict=True)]
    pivots = result["pivots"]
    value = sum(w[i] << j for j, i in enumerate(pivots))

    def bit(x):
        return (x & value).bit_count() % 2

    if any(bit(x) != b for x, b in zip(labels, w, strict=True)):
        raise ValueError("word violates the table")
    flips = set(result["flips"])
    fixed = set(pivots)
    d = []
    for i, (x, y) in enumerate(result["pairs"]):
        if i in fixed:
            d.append(w[i] - int(i in flips))
        else:
            d.append(bit(x) + bit(y) - 1 if i in flips else bit(x) - bit(y))
    signs = [v if v else 1 for v in d]
    for z, args, block in result["gates"]:
        target = sum(bit(x) for x in args) - bit(z) - 1
        free = [j for j in block if d[j] == 0]
        if len(free) % 2 != 1 or abs(target) != 1:
            raise ArithmeticError("unbalanced group")
        for j in free[: (len(free) - target) // 2]:
            signs[j] = -1
    return [(s, s if c == "Z" else -s) for s, c in zip(signs, word, strict=True)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--affine", type=Path, required=True)
    parser.add_argument(
        "--batch",
        type=int,
        help="use this coset batch size instead of the default search",
    )
    parser.add_argument("--word", help="one E/Z reading for a sign witness")
    parser.add_argument(
        "--large", action="store_true", help="allow outputs above 2048 sites"
    )
    args = parser.parse_args()
    try:
        table = json.loads(args.affine.read_text(encoding="utf8"))
        result = compile_table(
            table, max_sites=None if args.large else 2048, batch=args.batch
        )
        if args.word is not None:
            result.update(word=args.word, signs=witness(result, args.word))
        print(json.dumps(for_json(result), indent=2))
    except (OSError, ValueError) as e:
        parser.error(str(e))


if __name__ == "__main__":
    main()
