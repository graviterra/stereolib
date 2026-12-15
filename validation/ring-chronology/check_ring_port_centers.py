"""Enumerate joint first-denominator tests and replay a sharp abstract table.

A section fixes the XOR of two of the four exposed bits. The remaining
two bits are endpoints. See centers-*.tex for the reduction and converse.
"""

import json
import sys
from collections import Counter
from itertools import combinations
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_branch_parity import Centers, OddHalf, centers


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def bit(x, i):
    return (x >> i) & 1


def parity(x):
    return x.bit_count() & 1


# Each numbered test has two possible center parities, numbered 2*i and 2*i+1.
SECTIONS = tuple(
    (a, b, delta, *sorted(set(range(4)) - {a, b}))
    for a, b in combinations(range(4), 2)
    for delta in range(2)
)
STARS = {
    s: tuple(
        i
        for i, (a, b, delta, _, _) in enumerate(SECTIONS)
        if bit(s, a) ^ bit(s, b) == delta
    )
    for s in range(0, 16, 2)
}


def cross(i, j):
    """Coefficient for a symmetric off-diagonal entry. Bit zero holds the RHS."""
    return 1 << (24 * min(i, j) + max(i, j) + 1)


def compile_triples():
    lines = {}
    for s, star in STARS.items():
        variants = [2 * i + a for i in star for a in range(2)]
        for i, j, k in combinations(variants, 3):
            if (i ^ j ^ k) & 1 != parity(s):
                continue
            rhs = 0
            for v in (i, j, k):
                if (v & 1) != parity(s):
                    rhs ^= bit(s, SECTIONS[v // 2][3])
            row = cross(i, j) ^ cross(i, k) ^ cross(j, k) ^ rhs
            required = (1 << i) | (1 << j) | (1 << k)
            lines.setdefault(required, set()).add(row)
    return lines


TRIPLES = compile_triples()


def solve(odd, flexible):
    """Return one assignment of cross terms, or None for inconsistent equations."""
    active = sum(1 << (2 * i + bit(odd, i)) for i in range(12))
    active |= sum(2 << (2 * i) for i in range(12) if bit(flexible, i))
    pivots = {}
    for subset, rows in TRIPLES.items():
        if subset & ~active:
            continue
        for row in rows:
            while row:
                p = row.bit_length() - 1
                if not p:
                    return None
                if p not in pivots:
                    pivots[p] = row
                    break
                row ^= pivots[p]
    result = 0
    for p, row in sorted(pivots.items()):
        if parity(row & (result | 1)):
            result |= 1 << p
    return result


def check_odd_sets(odd, flexible, solution):
    """Independent all-dependency replay, including five or more positions."""
    total = 0
    for s, star in STARS.items():
        active = [
            2 * i + a
            for i in star
            for a in range(2)
            if bit(flexible, i) or a == bit(odd, i)
        ]
        for size in range(1, len(active) + 1, 2):
            for subset in combinations(active, size):
                if sum(i & 1 for i in subset) % 2 != parity(s):
                    continue
                lhs = sum(
                    bool(solution & cross(i, j)) for i, j in combinations(subset, 2)
                )
                rhs = sum(
                    bit(s, SECTIONS[i // 2][3]) for i in subset if (i & 1) != parity(s)
                )
                require((lhs ^ rhs) & 1 == 0, (s, subset))
                total += 1
    return total


def census():
    # A profile with both parities at i must also work with either one removed.
    candidates = {(x, 0) for x in range(4096)}
    counts = []
    dependencies = 0
    while candidates:
        good = set()
        for odd, flex in candidates:
            sol = solve(odd, flex)
            if sol is not None:
                dependencies += check_odd_sets(odd, flex, sol)
                good.add((odd, flex))
        counts.append(len(good))
        if not good:
            break
        if len(counts) == 4:
            masks = {flex for _, flex in good}
            require(len(masks) == 16, "triangle count")
            for mask in masks:
                degrees = Counter()
                frustrated = 0
                for i, (a, b, delta, _, _) in enumerate(SECTIONS):
                    if bit(mask, i):
                        degrees.update([a, b])
                        frustrated ^= delta
                require(sorted(degrees.values()) == [2, 2, 2] and frustrated, mask)
        candidates = {
            (x, m | 1 << j)
            for x, m in good
            for j in range(m.bit_length(), 12)
            if not bit(x, j) and (x ^ (1 << j), m) in good
        }
    require(counts == [1044, 1488, 768, 128, 0], counts)
    return {"profiles": counts, "odd_sets": dependencies}


def excess(rows, n):
    origin = rows[0]
    pivots = {}
    for v in [*rows, origin ^ ((1 << (2 * n)) - 1)]:
        v ^= origin
        while v:
            p = v.bit_length()
            if p not in pivots:
                pivots[p] = v
                break
            v ^= pivots[p]
    return len(pivots) - n


def pairs(h, y, k):
    return sum((bit(h, i) + 2 * bit(h ^ y, i)) << (2 * i) for i in range(k))


def example():
    """Seven ordinary pairs. The four edges in direction zero keep full excess."""
    k = 7
    rows = {}
    for s, section_ids in STARS.items():
        # The three sections fixing port zero against another port impose
        # c_i.g = parity(s) * (s_l + s_0). All six c_i are e_i + e_6 (even).
        for y in range(1 << k):
            if parity(y) != parity(s):
                continue
            candidates = [
                g
                for g in range(1 << k)
                if not parity(y & g)
                and all(
                    bit(g, i) ^ bit(g, 6) == parity(s) * bit(s, SECTIONS[i][3])
                    for i in section_ids
                    if i < 6
                )
            ]
            require(candidates, (s, y))
            # A fixed index for reproducibility; the verification below uses
            # the original paired rows, independently of these constraints.
            g = candidates[((127 * y + 31 * s + 17) ** 3 >> 5) % len(candidates)]
            upper = sum(parity(y >> (j + 1)) << j for j in range(k))
            rows[s, y] = pairs(g ^ upper, y, k)

    def append(tail, s, positions, flip=0):
        return tail + (
            (sum(bit(s, j) << i for i, j in enumerate(positions)) ^ flip) << (2 * k)
        )

    star = [append(v, s, (0, 1, 0, 2, 0, 3)) for (s, _), v in rows.items()]
    t = excess(star, k + 3)
    obstruction = centers(k + 3, star)
    require(isinstance(obstruction, OddHalf), "star passed")
    require(sum(obstruction.point) % 2 == 1, "sum parity")
    middle = []
    for i, (a, _, delta, l, r) in enumerate(SECTIONS):
        section = [
            append(v, s, (l, a, a, r), delta << 3)
            for (s, _), v in rows.items()
            if i in STARS[s]
        ]
        test = centers(k + 2, section)
        require(isinstance(test, Centers), ("middle", i))
        middle.append(excess(section, k + 2))
    edges = []
    for j in range(4):
        other = next(i for i in range(4) if i != j)
        ranks = []
        for x in STARS:
            if parity(x):
                continue
            patterns = {x, x ^ (1 << j)}
            selected = [
                append(v, s, (other, j), (bit(x, other) ^ bit(x, j)) << 1)
                for (s, _), v in rows.items()
                if s in patterns or (s ^ 15) in patterns
            ]
            require(isinstance(centers(k + 1, selected), Centers), ("edge", x, j))
            ranks.append(excess(selected, k + 1))
        edges.append(ranks)
    require(t == k and edges == [[7] * 4] + [[5] * 4] * 3, (t, edges))
    return {
        "rows_with_reversal": 2 * len(rows),
        "excess": t,
        "middle": middle,
        "edge_excess": edges,
        "star_odd_sum": sum(obstruction.point),
    }


if __name__ == "__main__":
    print(
        json.dumps(
            {"simultaneous": census(), "sharp_abstract_table": example()},
            indent=2,
            sort_keys=True,
        )
    )
