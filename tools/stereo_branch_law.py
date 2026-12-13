"""Compare integer populations with independently exchangeable pairs of branches.

Use one partial word and positive integer count per line. Positions correspond
to fixed sites. 0 and 1 are two orderings of unlike branches, and a dash is an
inactive pair of identical branches. A single subset of positions may be flipped
in ALL rows. Compare the complete joint laws of iid draws modulo this action.

A certificate factor specifies an active pattern and a subset of positions.
It reads zero on other patterns and otherwise reads (-1) to the parity of the
listed positions. The product is invariant under any common set of swaps.
Costs can be exponential in the largest number of active sites in one record
and, for tests involving three or more sites, in the parity trellis width.
The first appearance of each active class in the left file sets their order.
"""

import argparse
import json
from collections import defaultdict, deque
from collections.abc import Mapping
from math import gcd
from pathlib import Path

if __package__:
    from .parity_trellis import minimum_xor
    from .stereo_orbit_law import read_counts
else:
    from parity_trellis import minimum_xor
    from stereo_orbit_law import read_counts


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def _group(table, width):
    groups = defaultdict(dict)
    for word, count in table.items():
        if not isinstance(word, str) or len(word) != width or set(word) - set("01-"):
            raise ValueError("expected words of equal positive length over 0, 1 and -")
        if type(count) is not int or count <= 0:
            raise ValueError("expected positive integer counts")
        active = sum(1 << i for i, c in enumerate(word) if c != "-")
        value = sum(1 << i for i, c in enumerate(word) if c == "1")
        groups[active][value] = count
    return groups


def _spectrum(active, counts):
    """Integer Walsh transform on the local cube, indexed by global bit sets."""
    # Partial transforms keep keys sparse for as long as possible.
    values = counts
    for bit in _bits(active):
        nxt = {}
        for low in {key & ~bit for key in values}:
            a, b = values.get(low, 0), values.get(low | bit, 0)
            if a + b:
                nxt[low] = a + b
            if a - b:
                nxt[low | bit] = a - b
        values = nxt
    return values


def _solve(equations):
    """Solve dot(mask, swaps) = sign over F2, with free bits fixed to zero."""
    pivots = {}
    for mask, sign in equations:
        while mask:
            p = mask.bit_length() - 1
            if p not in pivots:
                pivots[p] = mask, sign
                break
            mask ^= pivots[p][0]
            sign ^= pivots[p][1]
        else:
            if sign:
                return None
    result = 0
    for i, (mask, sign) in sorted(pivots.items()):
        if ((mask & result).bit_count() & 1) != sign:
            result |= 1 << i
    return result


def _alignment(x, y, a, b):
    """Each species permits an affine set of shifts. Intersect them by elimination."""
    constraints = []
    for active, rows in x.items():
        target = y[active]
        if len(rows) != len(target):
            return None
        anchor = max(rows, key=rows.get)
        options = []
        for image, mass in target.items():
            if mass * a != rows[anchor] * b:
                continue
            shift = image ^ anchor
            if all(
                target.get(word ^ shift, 0) * a == n * b for word, n in rows.items()
            ):
                options.append(shift)
        if not options:
            return None
        # The differences from one match are exactly the stabilizer.
        # Express reduction modulo its span as equations in the unknown shifts.
        basis = {}
        for option in options:
            diff = option ^ options[0]
            while diff:
                bit = diff & -diff
                if bit not in basis:
                    basis[bit] = diff
                    break
                diff ^= basis[bit]
        forms = {bit: bit for bit in _bits(active)}
        for bit, column in sorted(basis.items()):
            pivot = forms.pop(bit)
            for other in _bits(column ^ bit):
                forms[other] ^= pivot
        constraints.extend(
            (mask, (mask & options[0]).bit_count() % 2) for mask in forms.values()
        )
    return _solve(constraints)


def _shortest(source, target, neighbors):
    queue = deque([source])
    came = {source: None}
    while queue:
        here = queue.popleft()
        for there, mask in neighbors(here):
            if there in came:
                continue
            came[there] = (here, mask)
            if there == target:
                path = []
                while there != source:
                    there, mask = came[there]
                    path.append(mask)
                return path[::-1]
            queue.append(there)
    return None


def _circuit(equations):
    """Shortest inconsistent XOR relation. Input has already failed elimination."""
    if all(mask.bit_count() <= 2 for mask, _ in equations):
        # Use vertex 0 for the common ground. The other vertices are one-hot
        # bit masks. The second sheet records the sign along the walk.
        graph = defaultdict(list)
        for mask, sign in equations:
            u = mask & -mask
            v = mask ^ u
            graph[u].append((v, sign, mask))
            graph[v].append((u, sign, mask))

        def neighbors(node):
            vertex, parity = node
            for v, sign, mask in graph[vertex]:
                yield (v, parity ^ sign), mask

        paths = (_shortest((root, 0), (root, 1), neighbors) for root in graph)
        return min((path for path in paths if path), key=len)

    # A minimum inconsistent product uses each frequency at most once.
    # The low bit is the sign. Every other coordinate must cancel.
    result = minimum_xor(((mask << 1) | sign for mask, sign in equations), 1)
    if result is None:
        raise ArithmeticError("elimination and signed-mask search disagree")
    return [equations[i][0] for i in result.selected]


def _positions(mask):
    return [x.bit_length() - 1 for x in _bits(mask)]


def _gap(factors):
    return {
        "first_difference": len(factors),
        "swaps": None,
        "certificate": [
            {"active": _positions(active), "parity": _positions(freq)}
            for active, freq in factors
        ],
    }


def compare(left, right):
    """Return an exact first distinguishing order or one global set of swaps."""
    if (
        not isinstance(left, Mapping)
        or not isinstance(right, Mapping)
        or not left
        or not right
    ):
        raise ValueError("both populations must be nonempty")
    first = next(iter(left))
    if not isinstance(first, str) or not first:
        raise ValueError("expected nonempty words")
    width = len(first)
    x, y = _group(left, width), _group(right, width)
    a, b = sum(left.values()), sum(right.values())
    g = gcd(a, b)
    a, b = a // g, b // g
    for active in sorted(x.keys() | y.keys()):
        if sum(x.get(active, {}).values()) * b != sum(y.get(active, {}).values()) * a:
            return _gap([(active, 0)])
    swaps = _alignment(x, y, a, b)
    if swaps is not None:
        for active, counts in x.items():
            moved = {word ^ (active & swaps): n * b for word, n in counts.items()}
            if moved != {word: n * a for word, n in y[active].items()}:
                raise ArithmeticError(
                    "proposed map does not reproduce the second population"
                )
        return {"first_difference": None, "swaps": _positions(swaps), "certificate": []}
    signs = {}
    carriers = {}
    # Keep the input order of classes. Sorting by site number can separate
    # adjacent chain choices and make the parity trellis exponentially wider.
    for active in x:
        f = _spectrum(active, x[active])
        h = _spectrum(active, y[active])
        for mask in sorted(f.keys() | h.keys()):
            if not mask:
                continue
            u, v = f.get(mask, 0) * b, h.get(mask, 0) * a
            if abs(u) != abs(v):
                return _gap([(active, mask)] * 2)
            sign = int(u != v)
            if mask in signs and signs[mask] != sign:
                return _gap([(carriers[mask], mask), (active, mask)])
            signs[mask] = sign
            carriers[mask] = active
    eq = list(signs.items())
    swaps = _solve(eq)
    if swaps is None:
        return _gap([(carriers[m], m) for m in _circuit(eq)])
    raise ArithmeticError("alignment and parity equations disagree")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    args = parser.parse_args()
    try:
        result = compare(read_counts(args.left), read_counts(args.right))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
