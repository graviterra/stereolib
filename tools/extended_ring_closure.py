"""Compile extended Hamming codes and two-block parity tables to ring equations.

A rank d column is a d-bit integer. Append an even-weight bit at vertex d.
For d >= 7 the specified basis must contain all pairs and quadruples odd
on each side of the split after (d+1)//2 vertices, or the distinct nonzero
columns must exhaust an affine hyperplane avoiding zero in any basis.
At lower ranks the existing balanced construction handles all inputs of
full row rank. Each coefficient pair corresponds to one requested site.
"""

import argparse
import json
from collections import deque
from functools import lru_cache
from itertools import combinations
from math import comb

import balanced_ring_closure as balanced
from affine_ring_closure import for_json
from contact_codes import basis
from signed_ring_flow import boundary, endpoints, orient


def hamming_extension(r):
    """Return the columns (1,x) in increasing x, starting with the parity site."""
    if type(r) is not int or r < 2:
        raise ValueError("use at least two original Hamming checks")
    return list(range(1 << r, 1 << (r + 1)))


def extended_column(h, d):
    """Move (y,x), with y in the highest bit, to the even-subset basis."""
    m = (d + 1) // 2
    left = h & ((1 << (m - 1)) - 1)
    right = (h & ((1 << (d - 1)) - 1)) ^ left
    parity = (h >> (d - 1)) ^ (left.bit_count() % 2)
    return left | (parity << (m - 1)) | (right << 1)


def reserve_size(d):
    m, n = (d + 1) // 2, (d + 2) // 2
    return m * n + n * comb(m, 3) + m * comb(n, 3)


def has_partition(columns, d):
    """Count distinct reserve columns after extending to even weight."""
    if d < 7 or len(columns) < reserve_size(d):
        return False
    m = (d + 1) // 2
    mask = (1 << m) - 1
    return sum(
        (h & mask).bit_count() % 2 and 1 <= h.bit_count() <= 4 for h in set(columns)
    ) == reserve_size(d)


def recognize(columns, d, syndrome=0):
    """Return columns and syndrome in a usable basis, or None if unsupported."""
    if (
        type(d) is not int
        or d < 1
        or not isinstance(columns, (list, tuple))
        or len(columns) < 2
        or d > len(columns)
        or type(syndrome) is not int
        or not 0 <= syndrome < 1 << d
        or any(type(h) is not int or not 0 <= h < 1 << d for h in columns)
    ):
        raise ValueError("expected a sequence of d-bit columns and a d-bit syndrome")
    if d <= 6:
        return (list(columns), syndrome) if len(basis(columns)) == d else None
    if has_partition(columns, d):
        return list(columns), syndrome

    # A complete extension can be supplied in any basis. Solve f(h)=1
    # on the nonzero labels. The count forces them to span the space,
    # so consistency gives the unique functional as the last column
    # of the row-reduced augmented matrix, read from low pivot to high.
    if len(columns) < 1 << (d - 1):
        return None
    labels = set(columns) - {0}
    if len(labels) != 1 << (d - 1):
        return None
    rows = basis((h << 1) | 1 for h in labels)
    if len(rows) != d:
        return None
    f = sum((row & 1) << i for i, row in enumerate(reversed(rows)))
    pivot = f.bit_length() - 1

    def transform(h):
        x = (h & ((1 << pivot) - 1)) | ((h >> (pivot + 1)) << pivot)
        y = (h & f).bit_count() % 2
        return extended_column((y << (d - 1)) | x, d)

    return [transform(h) for h in columns], transform(syndrome)


@lru_cache(maxsize=16)
def internal_pairs(q):
    """Match all triples to contained pairs with floor/ceiling capacities."""
    if q == 4:
        return {
            tuple(j for j in range(q) if j != i): tuple(
                j for j in range(q) if j not in (i, (i + 1) % q)
            )
            for i in range(q)
        }
    low, high = (q - 2) // 3, q // 3
    pairs = list(combinations(range(q), 2))
    triples = list(combinations(range(q), 3))
    slots = {pair: [] for pair in pairs}
    for triple in triples:
        for pair in combinations(triple, 2):
            slots[pair].append(triple)
    # First cover the mandatory slots by distinct triples. Then augment
    # from each unmatched triple to an unused slot, retaining all mandatory
    # slots. Fractional one-third assignments give both Hall inequalities.
    match = {}

    def augment(start, neighbours):
        queue = deque([start])
        back = {start: None}
        while queue:
            u = queue.popleft()
            for v in neighbours(u):
                if v in back:
                    continue
                back[v] = u
                if v not in match:
                    while v is not None:
                        u = back[v]
                        match[u], match[v] = v, u
                        v = back[u]
                    return
                w = match[v]
                back[w] = v
                queue.append(w)
        raise ArithmeticError("missing augmenting path")

    for pair in pairs:
        for j in range(low):
            augment((pair, j), lambda key: slots[key[0]])
    for triple in triples:
        if triple not in match:
            augment(
                triple,
                lambda t: (
                    (pair, j) for pair in combinations(t, 2) for j in range(high)
                ),
            )
    return {triple: match[triple][0] for triple in triples}


def site(h, d):
    """Two alternatives for a transformed column, prior to syndrome swaps."""
    m, n = (d + 1) // 2, (d + 2) // 2
    support = endpoints(h | ((h.bit_count() % 2) << d))
    a = tuple(i for i in support if i < m)
    b = tuple(i for i in support if i >= m)
    if len(a) == len(b) == 1:
        i, j = a[0], b[0] - m
        k = m + (j + 1) % n if (i + j) % 2 else (i + 1) % m
        return boundary((k, i)), boundary((k, m + j))
    if len(support) == 4 and len(a) % 2:
        triple, shift, q = (a, 0, m) if len(a) == 3 else (b, m, n)
        pair = internal_pairs(q)[tuple(i - shift for i in triple)]
        internal = tuple(i + shift for i in pair)
        return boundary(internal), boundary(
            tuple(i for i in support if i not in internal)
        )
    p = {m} if len(a) % 2 else set()
    return boundary(sorted(set(a) ^ p)), boundary(sorted(set(b) ^ p))


def build(columns, d, syndrome=0):
    """Return sparse (Z,E) options in the recognized basis and arm coefficients."""
    normalized = recognize(columns, d, syndrome)
    if normalized is None:
        raise ValueError("need full rank and a two-block reserve or complete extension")
    columns, syndrome = normalized
    if d <= 6:
        return balanced.build(columns, d, syndrome)
    m = (d + 1) // 2
    pairs = [site(h, d) for h in columns]
    index = {h: i for i, h in enumerate(columns)}
    for left, _ in pairs:
        for j, _ in left:
            if j < d:
                syndrome ^= 1 << j

    # Solve on the spanning tree from A to vertex d and B to vertex 0.
    def swap(h):
        i = index[h]
        pairs[i] = pairs[i][::-1]

    for j in range(m, d):
        if syndrome >> j & 1:
            swap(1 | (1 << j))
            syndrome ^= 1 | (1 << j)
    for j in endpoints(syndrome):
        swap(1 << j)
    scores = [(len(columns) + 1) ** i for i in range(d)] + [0]
    coeffs = []
    for pair in pairs:
        a, b = (sum(scores[i] * s for i, s in v) for v in pair)
        coeffs.append((a + b, a - b))
    return pairs, coeffs


def sign_block(block, q, offset):
    """Balance one block, using the sharper cyclic bound at five rows."""
    local = {j: tuple((i - offset, t) for i, t in v) for j, v in block.items()}
    if q != 5:
        return balanced.balance(local, q)
    signs = {}
    demand = [0] * q
    odd = {}
    for j, v in local.items():
        if v in odd:
            signs[odd.pop(v)], signs[j] = 1, -1
        else:
            odd[v] = j
    # Start the alternating signs just after the omitted vertex.
    # All five possible oriented vectors sum to zero.
    for v, j in odd.items():
        omitted = sum(range(q)) - sum(i for i, _ in v)
        signs[j] = dict(v)[(omitted + 1) % 5]
        for i, t in v:
            demand[i] -= signs[j] * t
    return signs, demand


def _sign(pairs, d, word):
    """Sign the chosen heavy terms first, then orient all selected edges."""
    m, n = (d + 1) // 2, (d + 2) // 2
    edges, first, second, signs = {}, {}, {}, {}
    for j, (choice, c) in enumerate(zip(pairs, word, strict=True)):
        v = choice[c == "E"]
        if not v:
            signs[j] = 1
        elif len(v) == 2:
            edges[j] = tuple(i for i, _ in v)
        elif v[0][0] < m:
            first[j] = v
        else:
            second[j] = v
    s, u = sign_block(first, m + 1, 0)
    t, v = sign_block(second, n, m)
    # Reverse a whole block to prevent reinforcement at the common vertex.
    if u[m] * v[0] > 0:
        t = {j: -x for j, x in t.items()}
        v = [-x for x in v]
    h = sum((i < m) != (k < m) for i, k in edges.values())
    if abs(u[m]) > h:
        # Too few selected edges across A|B. The first block's entry at
        # p=m is minus its total on A. Reduce its magnitude to h. The
        # internal edges of unselected cross options absorb the change.
        for j, w in first.items():
            if w[-1][0] == m and s[j] * w[-1][1] * u[m] < 0:
                for i, x in w:
                    u[i] += 2 * s[j] * x
                s[j] *= -1
                if abs(u[m]) <= h:
                    break
    demand = u[:m] + v
    demand[m] += u[m]
    signs.update(s)
    signs.update(t)
    signs.update(zip(edges, orient(list(edges.values()), demand), strict=True))
    return [(signs[j], signs[j] if c == "Z" else -signs[j]) for j, c in enumerate(word)]


def lift(columns, d, word, syndrome=0):
    """Give arm signs in the input site order for one valid E/Z word."""
    if type(d) is int and 1 <= d <= 6:
        return balanced.lift(columns, d, word, syndrome)
    pairs, coeffs = build(columns, d, syndrome)
    if not isinstance(word, str) or len(word) != len(columns) or set(word) - {"E", "Z"}:
        raise ValueError("need one E or Z per site")
    residual = syndrome
    for h, c in zip(columns, word, strict=True):
        if c == "E":
            residual ^= h
    if residual:
        raise ValueError("word fails the parity checks")
    result = _sign(pairs, d, word)
    if sum(a * s + b * t for (a, b), (s, t) in zip(coeffs, result, strict=True)):
        raise ArithmeticError("orientation did not close")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--hamming-extension",
        required=True,
        type=int,
        metavar="R",
        help="original check rank, before adding overall parity",
    )
    parser.add_argument(
        "--syndrome",
        type=int,
        default=0,
        help="target syndrome including top parity bit",
    )
    parser.add_argument(
        "--word", help="one E/Z word with the overall parity site first"
    )
    parser.add_argument(
        "--large", action="store_true", help="permit explicit outputs above 2048 sites"
    )
    args = parser.parse_args()
    try:
        r = args.hamming_extension
        if r >= 12 and not args.large:
            raise ValueError("use --large to expand this many sites")
        columns = hamming_extension(r)
        d = r + 1
        _, coeffs = build(columns, d, args.syndrome)
        result = {
            "rows": d,
            "columns": columns,
            "syndrome": args.syndrome,
            "dimension": len(columns) - d,
            "coefficients": coeffs,
            "forced_Z": 0,
        }
        if args.word is not None:
            result.update(
                word=args.word, signs=lift(columns, d, args.word, args.syndrome)
            )
        print(json.dumps(for_json(result), indent=2))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
