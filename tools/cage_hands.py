"""Signed configurations on the Tutte–Coxeter graph and its two halves.

The first 15 vertices are unordered pairs of six letters. The next 15
are perfect matchings, numbered via an incidence-reversing involution.
Numpy is only needed for the full census of 2**30 simultaneous assignments.
No assumption of geometric realizability.
"""

import argparse
import json
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations

from odd_correlations import krawtchouk

LETTERS = tuple(range(6))
PAIRS = tuple(combinations(LETTERS, 2))


def matchings(letters):
    if not letters:
        yield ()
        return
    for j in range(1, len(letters)):
        for part in matchings(letters[1:j] + letters[j + 1 :]):
            yield ((letters[0], letters[j]), *part)


MATCHINGS = tuple(matchings(LETTERS))


def parity(items):
    return sum(a > b for a, b in combinations(items, 2)) % 2


def row(g):
    """Action on the twisted alternating square, one-based signed images."""
    sign = 1 - 2 * parity(g)
    return tuple(
        sign
        * (1 if g[i] < g[j] else -1)
        * (1 + PAIRS.index(tuple(sorted((g[i], g[j])))))
        for i, j in PAIRS
    )


def locations():
    """At pair ij use the even list ijabcd to order its three neighbours."""
    out = []
    for i, j in PAIRS:
        a, b, c, d = (x for x in LETTERS if x not in (i, j))
        if parity((i, j, a, b, c, d)):
            c, d = d, c
        neighbors = []
        for partner in (b, c, d):
            pairs = (
                (i, j),
                tuple(sorted((a, partner))),
                tuple(sorted({b, c, d} - {partner})),
            )
            neighbors.append(MATCHINGS.index(tuple(sorted(pairs))))
        out.append(tuple(neighbors))
    return tuple(out)


def matching_terms():
    for matching in MATCHINGS:
        mask = sum(1 << PAIRS.index(pair) for pair in matching)
        yield mask, 1 - 2 * parity([a for pair in matching for a in pair])


TERMS = tuple(matching_terms())


def pfaffian(x):
    return sum(-s if (x & mask).bit_count() % 2 else s for mask, s in TERMS)


# Lexicographically first part-exchanging involution for these orderings.
# DUAL[i] is a matching index in MATCHINGS. After this renumbering the
# two parts have the same adjacency lists in exactly the same port order.
DUAL = (0, 4, 8, 10, 12, 13, 9, 5, 7, 2, 6, 11, 14, 3, 1)
NEIGHBORS = tuple(tuple(DUAL.index(j) for j in nbrs) for nbrs in locations())
HALF = (1 << 15) - 1


def _derived(p):
    """Transport a sign by the parity of the three incident ports."""
    return tuple(
        (1 + p[i]) * (1 - 2 * parity([NEIGHBORS[p[i]].index(j) for j in slots]))
        for i, slots in enumerate(p[15:])
    )


@lru_cache(maxsize=1)
def parts():
    if any(i not in NEIGHBORS[j] for i, ns in enumerate(NEIGHBORS) for j in ns):
        raise ArithmeticError("proposed duality is not an involution of the graph")
    result = []
    for g in permutations(LETTERS):
        u = row(g)
        a = [abs(v) - 1 for v in u]
        b = [
            DUAL.index(
                MATCHINGS.index(
                    tuple(sorted(tuple(sorted((g[i], g[j]))) for i, j in MATCHINGS[k]))
                )
            )
            for k in DUAL
        ]
        first = _derived([*a, *[tuple(b[j] for j in ns) for ns in NEIGHBORS]])
        second = _derived([*b, *[tuple(a[j] for j in ns) for ns in NEIGHBORS]])
        if u != first:
            raise ArithmeticError("port and twisted-pair actions disagree")
        result.append((first, second))
    if {a for a, _ in result} != {b for _, b in result}:
        raise ArithmeticError("duality does not normalize the action")
    return tuple(result)


def actions():
    """All 1440 maps including exchange of the two parts."""

    def shift(v):
        return tuple(i + (15 if i > 0 else -15) for i in v)

    for a, b in parts():
        yield a + shift(b)
        yield shift(a) + b


def apply(g, x):
    return sum(1 << (abs(j) - 1) for i, j in enumerate(g) if bool(x >> i & 1) ^ (j < 0))


def _fixed(g, mirror):
    """Count sign assignments fixed by one map, possibly followed by mirror."""
    todo = set(range(len(g)))
    count = 1
    while todo:
        x = min(todo)
        odd = False
        while x in todo:
            todo.remove(x)
            odd ^= (g[x] < 0) ^ mirror
            x = abs(g[x]) - 1
        if odd:
            return 0
        count *= 2
    return count


def burnside(group):
    maps = list(group)
    counts = []
    for mirror in (False, True):
        n, rem = divmod(sum(_fixed(g, mirror) for g in maps), len(maps))
        if rem:
            raise ArithmeticError("nonintegral orbit count")
        counts.append(n)
    return {
        "classes": counts[0],
        "self_mirror": counts[1],
        "mirror_pairs": (counts[0] - counts[1]) // 2,
    }


def half_orbits():
    left = set(range(1 << 15))
    for x in range(1 << 15):
        if x in left:
            orbit = {apply(g, x) for g, _ in parts()}
            if not orbit <= left or any(pfaffian(y) != pfaffian(x) for y in orbit):
                raise ArithmeticError("Pfaffian changed in an orbit")
            left -= orbit
            yield x, len(orbit)


def summary():
    half = list(half_orbits())
    if any(pfaffian(x) == 0 for x, _ in half):
        raise ArithmeticError("Pfaffian vanishes")
    by_value = Counter(pfaffian(x) for x, _ in half)
    counts = burnside(a for a, _ in parts())
    if counts["classes"] != len(half) or counts["self_mirror"]:
        raise ArithmeticError("half census disagrees with orbit enumeration")
    return {
        "one_part": counts,
        "half_classes_by_pfaffian": dict(sorted(by_value.items())),
        "both_parts": burnside(actions()),
    }


def _map_table(rows, words):
    """All images of a short list under all maps in the given row order."""
    import numpy as np

    words = np.asarray(words, dtype=np.uint16)
    masks = np.array([apply(g, 0) for g in rows], dtype=np.uint16)
    answer = np.broadcast_to(masks, (len(words), len(rows))).copy()
    for i in range(15):
        bits = np.array([1 << (abs(g[i]) - 1) for g in rows], dtype=np.uint16)
        answer[(words >> i) & 1 != 0] ^= bits
    return answer


def census():
    """Count by exact first order, with orbit and labelled multiplicities.

    Fix one half-orbit representative x. Unless Pf(y)=-Pf(x) we already
    have a cubic distinction. One-site averages vanish. For opposite
    values use relative Hamming distances in the two cosets and the
    binary Krawtchouk recurrence. No array has 2**30 entries.
    """
    import numpy as np

    result = summary()
    aa, bb = zip(*parts(), strict=True)
    kraw = np.array(
        [[krawtchouk(30, d, k) for d in range(31)] for k in range(1, 31, 2)],
        dtype=np.int64,
    )
    if any(sum(1 - 2 * int(g[i] < 0) for g in aa) for i in range(15)):
        raise ArithmeticError("linear mean did not vanish")
    half = list(half_orbits())
    by_pf = {}
    for y in range(1 << 15):
        by_pf.setdefault(pfaffian(y), []).append(y)
    xs = _map_table(aa, [x for x, _ in half])

    def inverse(row):
        back = [0] * len(row)
        for i, j in enumerate(row, 1):
            back[abs(j) - 1] = i if j > 0 else -i
        return back

    xs_back = _map_table([inverse(g) for g in bb], [x for x, _ in half])
    labels = Counter()
    mass = Counter()
    sample = {}
    for value, other in sorted(by_pf.items()):
        yy = np.array(other, dtype=np.uint16)
        dy = np.bitwise_count(_map_table(bb, yy) ^ yy[:, None])
        for i, (x, mult) in enumerate(half):
            if pfaffian(x) != -value:
                continue
            same = dy + np.bitwise_count(xs[i] ^ x)
            cross = np.bitwise_count(yy[:, None] ^ xs_back[i]) + np.bitwise_count(
                yy[:, None] ^ xs[i]
            )
            stabilizer = (same == 0).sum(axis=1) + (cross == 0).sum(axis=1)
            match = (cross == 30).any(axis=1)
            labels[0] += mult * int(match.sum())
            mass[0] += mult * int(stabilizer[match].sum())
            if match.any() and 0 not in sample:
                sample[0] = int(x) + (int(yy[match][0]) << 15)
            left = ~match
            for k in range(3, 31, 2):
                if not left.any():
                    break
                poly = kraw[k // 2]
                values = poly[same[left]].sum(axis=1) + poly[cross[left]].sum(axis=1)
                if (values < 0).any():
                    raise ArithmeticError("negative sum of squares")
                found = np.flatnonzero(left)[values > 0]
                if len(found):
                    labels[k] += mult * len(found)
                    mass[k] += mult * int(stabilizer[found].sum())
                    left[found] = False
                    sample.setdefault(k, int(x) + (int(yy[found[0]]) << 15))
            if left.any():
                raise ArithmeticError("unmatched record with no distinguishing product")
    # The remaining assignments have nonzero sum of the two Pfaffians.
    opposites = sum(len(group) * len(by_pf[-value]) for value, group in by_pf.items())
    if sum(labels.values()) != opposites:
        raise ArithmeticError("lost an assignment")
    result["opposite_pfaffians"] = opposites
    result["opposite_and_cubic"] = labels[3]
    labels[3] += (1 << 30) - opposites
    total = result["both_parts"]["classes"]
    mass[3] += total * 1440 - sum(mass.values())
    sample.setdefault(3, 0)
    if (
        any(n % 1440 for n in mass.values())
        or mass[0] // 1440 != result["both_parts"]["self_mirror"]
    ):
        raise ArithmeticError("stabilizer sums disagree with independent counts")
    result["full_by_order"] = {
        ("self" if not k else str(k)): {
            "labelled": labels[k],
            "classes": mass[k] // 1440,
            "example": format(sample[k], "030b")[::-1],
        }
        for k in sorted(labels)
    }
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-orders", action="store_true")
    args = parser.parse_args()
    print(json.dumps(census() if args.all_orders else summary(), indent=2))


if __name__ == "__main__":
    main()
