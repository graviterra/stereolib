"""Rule out ten sites with a specified rational type B anchor, for all p > 419.

Every five sites must span and have type A or B, and no three may be
collinear. The stable-quintuple exclusion is a separate prerequisite.
The default list uses all reduced u/v with 1 <= v < |u| <= 8, except ±2.
Call check_ratios(pairs) with other (numerator, denominator) pairs to
test a different finite list. An unsupported pivot or an unresolved case
raises AssertionError, including under python3 -BO.
"""

import json
from collections import Counter
from itertools import chain, combinations, permutations
from math import gcd, lcm, prod

from check_ring_stable_quintuples import (
    INDICES,
    LIMIT,
    PAIRS,
    a_lines,
    admissible,
    b_lines,
    cuts,
    large,
    omit,
    pivot,
    primitive,
    register,
    require,
)

RATIOS = tuple(
    (sign * u, v)
    for u in range(3, 9)
    for v in range(1, u)
    if gcd(u, v) == 1
    for sign in (1, -1)
)


def chart(anchor, t):
    # Quotient by the anchor, setting coordinate zero to zero. This is
    # injective on any chart with one coordinate fixed to zero.
    return tuple(anchor[0] * t[i] - anchor[i] * t[0] for i in INDICES)


def line_key(left, right):
    # A unit minor guarantees that the Pluecker coordinates still specify
    # this entire line at every prime considered, including after scaling.
    pivot(left, right)
    return primitive(tuple(left[i] * right[j] - left[j] * right[i] for i, j in PAIRS))


def on_line(t, key):
    # Exact incidence implies incidence at every represented prime. Extra
    # incidences appearing only after reduction need not be detected.
    minors = dict(zip(PAIRS, key, strict=True))
    return all(
        t[i] * minors[j, k] - t[j] * minors[i, k] + t[k] * minors[i, j] == 0
        for i, j, k in combinations(INDICES, 3)
    )


def line_points(line, forms):
    for u, v in sorted(forms):
        t = tuple(v * x - u * y for x, y in zip(*line, strict=True))
        require(large(gcd(*t)) == 1, t)
        yield primitive(t)


def initial(anchor, stats):
    """Generate isolated sites and keep free lines without discretizing them."""
    sites = {}
    lines = {}
    for left, right in chain(b_lines(), a_lines(anchor)):
        stats["lines"] += 1
        require(
            any(x == y == 0 for x, y in zip(left, right, strict=True)), (left, right)
        )
        line = chart(anchor, left), chart(anchor, right)
        key = line_key(*line)
        for i in INDICES:
            forms = cuts(*(omit(anchor, v, i) for v in line))
            if forms is not None:
                for t in line_points(line, forms):
                    register(sites, anchor, t, False)
                break
        else:
            lines[key] = line
    require(stats["lines"] == 400 and len(lines) <= 2, (anchor, stats, len(lines)))
    # Any omitted point is already covered by the corresponding free line.
    sites = {
        t: m for t, m in sites.items() if not any(on_line(t, key) for key in lines)
    }
    stats["free_lines"] = len(lines)
    stats["off_line_candidates"] = len(sites)
    return sites, lines


def mixed(anchor, t, u, i, j):
    """Dependence for t,u and three anchor sites, linear in either new site."""
    v, w = omit(anchor, t, i), omit(anchor, u, i)
    b, c = v[j - 1], w[j - 1]
    return tuple(b * w[l] - c * v[l] for l in range(4) if l != j - 1) + (
        -c * v[4],
        b * w[4],
    )


def compatible(anchor, t, u, mask):
    for i, j in PAIRS:
        z = mixed(anchor, t, u, i, j)
        if not any(z):
            return 1  # Coplanar five.
        mask = gcd(mask, admissible(primitive(z), False))
        if mask == 1:
            break
    return mask


def cliques(anchor, sites, limit):
    # The prime divisibility masks use 0 for all primes and 1 for none.
    def grow(chosen, remaining, mask):
        yield chosen, mask
        if len(chosen) == limit:
            return
        for i, t in enumerate(remaining):
            common = gcd(mask, sites[t])
            for u in chosen:
                if common == 1:
                    break
                common = compatible(anchor, t, u, common)
            if common != 1:
                yield from grow(chosen + (t,), remaining[i + 1 :], common)

    return grow((), list(sites), 0)


def force_line(anchor, line, chosen, mask):
    # With a fixed outside site, the mixed five-site tests give ten more
    # chances to cut this projective line to finitely many possible points.
    for t in chosen:
        for i, j in PAIRS:
            forms = cuts(*(mixed(anchor, t, v, i, j) for v in line))
            if forms is None:
                continue
            candidates = {}
            for point in line_points(line, forms):
                register(candidates, anchor, point, False)
            sites = {}
            for point, m in candidates.items():
                allowed = gcd(m, mask)
                for u in chosen:
                    if allowed == 1:
                        break
                    allowed = compatible(anchor, u, point, allowed)
                if allowed != 1:
                    sites[point] = allowed
            return sites
    return None


SIGNED_PERMUTATIONS = tuple(
    ((-1) ** sum(p[i] > p[j] for i, j in combinations(range(4), 2)), p)
    for p in permutations(range(4))
)


def determinant(rows):
    return sum(
        sign * prod(row[i] for row, i in zip(rows, p, strict=True))
        for sign, p in SIGNED_PERMUTATIONS
    )


def all_fives(anchor, chosen, mask):
    """Check the higher intersections by signed minors, independent of omit()."""
    basis = [tuple(int(i == j) for i in INDICES) for j in INDICES]
    old = tuple(chart(anchor, t) for t in basis)
    for group in combinations(old + chosen, 5):
        rows = [v[1:] for v in group]
        # The rows have not been divided by their sums. To obtain the
        # dependence for the normalized sites, multiply each cofactor
        # by that row's sum. All five sums must be units at a valid prime.
        z = tuple(
            (-1) ** i * sum(rows[i]) * determinant(rows[:i] + rows[i + 1 :])
            for i in INDICES
        )
        if not any(z):
            return 1
        mask = gcd(mask, admissible(primitive(z), False))
        if mask == 1:
            break
    return mask


def complete(anchor, chosen, mask, lines, stats):
    candidates = {}
    free = []
    for key, line in lines.items():
        forced = force_line(anchor, line, chosen, mask)
        if forced is None:
            free.append(key)
        else:
            for t, m in forced.items():
                candidates[t] = lcm(candidates.get(t, 1), m)
    for extra, common in cliques(anchor, candidates, 5 - len(chosen)):
        fixed = chosen + extra
        if len(fixed) + 2 * len(free) < 5:
            continue
        stats["after_line_cuts"] += 1
        # Subtract sites already lying on a still-free line. Even two
        # such lines can only supply the sum of their remaining capacities.
        room = sum(2 - sum(on_line(t, key) for t in fixed) for key in free)
        if len(fixed) + room < 5:
            stats["excluded_by_incidence"] += 1
            continue
        stats["full_checks"] += 1
        remaining = all_fives(anchor, fixed, common)
        require(remaining == 1, ("unresolved", anchor, fixed, free, remaining))


def check_ratio(u, v):
    require(type(u) is int and type(v) is int and v > 0 and gcd(u, v) == 1, (u, v))
    anchor = (v, -2 * v, u, -2 * u, v + u)
    require(all(large(x) == 1 for x in anchor), anchor)
    require(all(large(anchor[i] + anchor[j]) == 1 for i, j in PAIRS), anchor)
    stats = Counter()
    sites, lines = initial(anchor, stats)
    for chosen, mask in cliques(anchor, sites, 5):
        stats[f"cliques_{len(chosen)}"] += 1
        if len(chosen) + 2 * len(lines) >= 5:
            stats["initially_possible"] += 1
            complete(anchor, chosen, mask, lines, stats)
    return dict(stats)


def check_ratios(pairs=RATIOS):
    totals = Counter()
    records = []
    for u, v in pairs:
        stats = check_ratio(u, v)
        totals.update(stats)
        records.append({"ratio": [u, v], **stats})
    return {
        "prime_strictly_above": LIMIT,
        "ratios": len(records),
        "totals": dict(totals),
        "records": records,
    }


if __name__ == "__main__":
    print(json.dumps(check_ratios(), indent=2, sort_keys=True))
