"""Classify native three- and four-site supports for one signed closure.

A word w selects entry w_i from pair i, using site 0 as the low bit, Z=0
and E=1.  Its support bit is 1 << w.  We export the least integer mask in
each orbit under site permutations and independent Z/E exchanges.
A witness lists [|a_i+b_i|, |a_i-b_i|] for each site.  Recover signed integer
arms as ((Z+E)//2, (Z-E)//2).  Swapping a pair negates the second arm.

The finite grid supplies witnesses and *only* proves upper bounds and
integer minima.  For the exclusion proof allow arbitrary real columns
x_(i,0), x_(i,1), as signs can absorb their signs and the change of variables
x_(i,0)=a_i+b_i, x_(i,1)=a_i-b_i is invertible.  A word is supported iff
one signed sum of the selected columns is zero.  For every required word
choose one such equation.  A choice works iff no forbidden word equation
vanishes on the entire simultaneous solution space.  Indeed a finite union
of proper real linear subspaces cannot cover that space (multiply their
nonzero linear forms).  Thus the search handles zeros and degeneracies too.

At a search node each column is a linear form in d free real variables,
represented by its integer coefficient tuple.  For a nonzero equation h
with pivot h[k], replace a form z by (h[k]*z[j]-z[k]*h[j]) for j != k.
This parametrizes exactly the kernel, scaling the other free variables by
the nonzero h[k].  At d=1 the entire nonzero line has the same support.
The zero vector supports every word and is already covered by the grid.
"""

import argparse
import json
from collections import Counter
from itertools import combinations_with_replacement, permutations, product
from math import gcd
from pathlib import Path


def orbits(n):
    """Map every labeled mask to its representative."""
    size = 1 << n
    representative = [-1] * (1 << size)
    maps = []
    for perm in permutations(range(n)):
        moved = [
            sum(((w >> j) & 1) << i for i, j in enumerate(perm)) for w in range(size)
        ]
        for swap in range(size):
            maps.append([1 << (w ^ swap) for w in moved])
    for mask, current in enumerate(representative):
        if current != -1:
            continue
        words = [w for w in range(size) if (mask >> w) & 1]
        for mapping in maps:
            representative[sum(mapping[w] for w in words)] = mask
    assert min(representative) == 0
    return representative


def closes(x, y, z, t=0):
    # Divide into two pairs. Their attainable absolute sums must intersect.
    return x + y in (z + t, abs(z - t)) or abs(x - y) in (z + t, abs(z - t))


def support(pairs):
    return sum(
        1 << w for w, terms in enumerate(product(*reversed(pairs))) if closes(*terms)
    )


def grid(n, bound):
    """Enumerate all integer arms through bound, modulo the orbit action.

    Signed arms of absolute values u <= v give (u+v,v-u) or its reverse.
    Ordering by v makes the last pair record the maximum absolute arm.
    Retain oriented witnesses, so no inverse permutations are needed.
    """
    choices = [(v + u, v - u) for v in range(bound + 1) for u in range(v + 1)]
    for pairs in combinations_with_replacement(choices, n):
        yield pairs, sum(pairs[-1]) // 2


def equations(columns, indices, seen):
    """Distinct normalized equations, or [None] if closure is automatic.

    A column never used in earlier required words can have its sign chosen
    independently by a change of variable, preserving every support.  Set
    each such sign to +.  If none are new, fix the overall sign instead.
    """
    free = [j for j in indices if j in seen]
    if len(free) == len(indices):
        free.pop()
    rows = set()
    for signs in product((1, -1), repeat=len(free)):
        selected = dict(zip(free, signs))
        vectors = [
            columns[j] if selected.get(j, 1) == 1 else tuple(-v for v in columns[j])
            for j in indices
        ]
        h = tuple(map(sum, zip(*vectors)))
        divisor = gcd(*h)
        if divisor == 0:
            return [None]
        if next(v for v in h if v) < 0:
            divisor = -divisor
        rows.add(tuple(v // divisor for v in h))
    return sorted(rows)


def restrict(columns, h):
    k = next(j for j, x in enumerate(h) if x)
    others = [j for j in range(len(h)) if j != k]
    return tuple(tuple(h[k] * z[j] - z[k] * h[j] for j in others) for z in columns)


def real_feasible(n, mask):
    """Decide exact support without a bound on real coefficients."""
    size = 1 << n
    indices = [tuple(2 * i + ((w >> i) & 1) for i in range(n)) for w in range(size)]
    required = [w for w in range(size) if (mask >> w) & 1]
    forbidden = [w for w in range(size) if not (mask >> w) & 1]
    if not forbidden:
        return True
    # Force columns used by early words to be as numerous as possible.
    order, seen = [], set()
    while required:
        w = max(
            required,
            key=lambda v: (
                len(set(indices[v]) - seen),
                sum((v ^ u).bit_count() for u in order),
            ),
        )
        required.remove(w)
        order.append(w)
        seen.update(indices[w])
    # If the two forms agree up to sign, flipping this site preserves support.
    essential = [
        2 * i for i in range(n) if any((mask >> (w ^ (1 << i))) & 1 for w in forbidden)
    ]

    def visit(columns, depth, used):
        if len(columns[0]) == 1:
            values = [abs(z[0]) for z in columns]

            def valid(w):
                return closes(*(values[j] for j in indices[w]))

            return all(valid(w) for w in order[depth:]) and not any(
                valid(w) for w in forbidden
            )
        for j in essential:
            a, b = columns[j : j + 2]
            if a == b or all(x == -y for x, y in zip(a, b)):
                return False
        if depth == len(order):
            # All sign patterns are needed here, including unused columns.
            return all(
                equations(columns, indices[w], range(2 * n)) != [None]
                for w in forbidden
            )
        chosen = indices[order[depth]]
        following = used.union(chosen)
        for h in equations(columns, chosen, used):
            if visit(
                columns if h is None else restrict(columns, h), depth + 1, following
            ):
                return True
        return False

    identity = tuple(tuple(int(i == j) for i in range(2 * n)) for j in range(2 * n))
    return visit(identity, 0, set())


def classify(n, bound):
    rep = orbits(n)
    weights = Counter(rep)
    witnesses = dict.fromkeys(sorted(weights))
    prices = {}
    # A sorted grid generally lands on a different member of an orbit.
    # Orient it by swapping and permuting pairs to the chosen representative.
    for pairs, cost in grid(n, bound):
        key = rep[support(pairs)]
        if cost >= prices.get(key, bound + 1):
            continue
        prices[key] = cost
        witnesses[key] = pairs
    for key in prices:
        pairs = witnesses[key]
        witnesses[key] = next(
            oriented
            for moved in permutations(pairs)
            for oriented in product(*[(p, p[::-1]) for p in moved])
            if support(oriented) == key
        )

    counts = Counter()
    by_size = Counter()
    for key, pairs in witnesses.items():
        if pairs is None:
            if real_feasible(n, key):
                raise ValueError(f"grid bound too low for {n} sites, mask {key}")
            continue
        assert support(pairs) == key
        assert all((a + b) % 2 == 0 for a, b in pairs)
        assert prices[key] == max((a + b) // 2 for a, b in pairs)
        counts[prices[key]] += weights[key]
        by_size[key.bit_count()] += weights[key]
    summary = {
        "orbits": len(weights),
        "feasible_orbits": len(prices),
        "feasible_including_empty": sum(counts.values()),
        "excluded": len(rep) - sum(counts.values()),
        "by_size": [by_size[k] for k in range((1 << n) + 1)],
        "by_minimum_max_arm": [counts[k] for k in range(max(counts) + 1)],
    }
    return summary, witnesses


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path, metavar="DIRECTORY")
    args = parser.parse_args()
    report, tables = {}, {}
    for n, bound in [(3, 4), (4, 8)]:
        report[n], tables[n] = classify(n, bound)
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
        output = args.export / "supports.json"
        output.write_text(json.dumps(tables, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    main()
