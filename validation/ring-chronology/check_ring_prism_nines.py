"""Independent orbit enumeration for five-hollow sets in dimension three.

Start from a tetrahedron. Forbid an extension exactly when it completes
a weighted p-sum on at most five sites. Remove affine copies using every
tetrahedron of a candidate, without assuming any particular circuit or
plane configuration. The calculation uses only Python's standard library.
"""

import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations, product


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def compositions(p, size):
    """All ways to distribute p copies across size occupied sites."""
    for cuts in combinations(range(1, p), size - 1):
        yield tuple(b - a for a, b in zip((0, *cuts), (*cuts, p), strict=True))


def extensions(p, points):
    """Return a function generating all admissible extensions of a site set."""
    weights = {}
    for size in range(1, 5):
        # t copies of the new point determine it from the old sites, since
        # t is nonzero modulo p. Different choices can force the same point.
        weights[size] = {
            tuple(-a * pow(t, -1, p) % p for a in old)
            for *old, t in compositions(p, size + 1)
        }
    # The coordinates of a weighted sum are each <= 4(p-1)^2. Pack in
    # larger radix to add whole vectors without any carries between slots.
    base = 4 * (p - 1) ** 2 + 1
    packed = [(x * base + y) * base + z for x, y, z in points]

    @lru_cache(maxsize=20000)
    def banned(support):
        rows = [packed[i] for i in support]
        mask = 0
        for coefficients in weights[len(support)]:
            value = sum(a * b for a, b in zip(rows, coefficients, strict=True))
            xy, z = divmod(value, base)
            x, y = divmod(xy, base)
            mask |= 1 << (((x % p) * p + y % p) * p + z % p)
        return mask

    def admissible(sites):
        free = (1 << len(points)) - 1
        # The singleton bans remove already occupied points.
        for size in range(1, 5):
            for support in combinations(sites, size):
                free &= ~banned(support)
                if not free:
                    return
        while free:
            bit = free & -free
            yield bit.bit_length() - 1
            free ^= bit

    return admissible


def sub(x, y):
    return x[0] - y[0], x[1] - y[1], x[2] - y[2]


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def dot(x, y):
    return x[0] * y[0] + x[1] * y[1] + x[2] * y[2]


def frames(p, points, sites, bases):
    """Express the extra points in each unordered affine basis, via Cramer."""
    rows = [points[i] for i in sites]
    for (i, j, k, l), rest in bases:
        origin = rows[l]
        a, b, c = sub(rows[i], origin), sub(rows[j], origin), sub(rows[k], origin)
        u = cross(b, c)
        d = dot(a, u) % p
        if not d:
            continue
        inverse = pow(d, -1, p)
        v, w = cross(c, a), cross(a, b)
        extra = []
        for t in rest:
            z = sub(rows[t], origin)
            x1 = dot(z, u) * inverse % p
            x2 = dot(z, v) * inverse % p
            x3 = dot(z, w) * inverse % p
            extra.append((x1 * p + x2) * p + x3)
        yield extra


def signatures(p, points):
    """Identify all 24 reorderings of a tetrahedron using barycentric digits."""
    table = []
    first = []
    for row in points:
        v = (*row, (1 - sum(row)) % p)
        ids = tuple((x * p + y) * p + z for x, y, z, _ in permutations(v))
        table.append(ids)
        least = min(ids)
        first.append((least, [i for i, x in enumerate(ids) if x == least]))

    def key(extra):
        # A lexicographically minimal reordering places the smallest
        # available point label first. Include all ties for that first point.
        least = min(first[x][0] for x in extra)
        return min(
            tuple(sorted(table[y][perm] for y in extra))
            for x in extra
            if first[x][0] == least
            for perm in first[x][1]
        )

    return key


def representatives(p):
    points = list(product(range(p), repeat=3))
    extend = extensions(p, points)
    key = signatures(p, points)
    basis = (0, 1, p, p * p)
    # Smaller affine ranks cannot supply even five sites. Normalize a
    # line to the first p indices and a plane to the first p².
    require(all(i >= p for i in extend(basis[:2])), p)
    for i in extend(basis[:3]):
        if i < p * p:
            require(all(j >= p * p for j in extend((*basis[:3], i))), (p, i))
    level = [basis]
    counts = {4: 1}
    for size in range(5, 11):
        candidates = {}
        for old in level:
            for i in extend(old):
                sites = old + (i,)
                candidates[key(sites[4:])] = sites
        if size == 10:
            require(not candidates, (p, next(iter(candidates.values()), None)))
            counts[size] = 0
            break
        # Two candidates are equivalent exactly when some choice of a
        # tetrahedron in the first maps it to the standard one in the second.
        bases = [
            (b, [i for i in range(size) if i not in b])
            for b in combinations(range(size), 4)
        ]
        level = []
        while candidates:
            _, sites = candidates.popitem()
            level.append(sites)
            for extra in frames(p, points, sites, bases):
                candidates.pop(key(extra), None)
        counts[size] = len(level)
    return counts, [[points[i] for i in s] for s in level]


def smallest_sum(p, sites):
    """Directly test the p-sum definition again on the nine-point outputs."""
    for size in range(2, min(len(sites), p) + 1):
        weights = list(compositions(p, size))
        for support in combinations(sites, size):
            columns = tuple(zip(*support, strict=True))
            for w in weights:
                if all(
                    sum(a * b for a, b in zip(w, x, strict=True)) % p == 0
                    for x in columns
                ):
                    counts = dict(zip(support, w, strict=True))
                    return [counts.get(q, 0) for q in sites]
    return None


def is_prism(p, sites):
    """Find three corners and disjoint parallel pairs above their midpoints."""
    pairs = defaultdict(list)
    for a, b in combinations(sites, 2):
        center = tuple((x + y) % p for x, y in zip(a, b, strict=True))
        delta = sub(a, b)
        inv = pow(next(x for x in delta if x), -1, p)
        direction = tuple(x * inv % p for x in delta)
        pairs[center].append((direction, a, b))
    for corners in combinations(sites, 3):
        keys = [
            tuple((x + y) % p for x, y in zip(a, b, strict=True))
            for a, b in combinations(corners, 2)
        ]
        for chosen in product(*(pairs[key] for key in keys)):
            if len({d for d, _, _ in chosen}) > 1:
                continue
            used = set(corners)
            for _, a, b in chosen:
                used.update((a, b))
            if len(used) == 9:
                return True
    return False


def check(p, expected):
    counts, nines = representatives(p)
    histogram = Counter()
    examples = []
    for sites in nines:
        witness = smallest_sum(p, sites)
        prism = is_prism(p, sites)
        size = sum(bool(x) for x in witness) if witness else None
        histogram[prism, size] += 1
        examples.append({"points": sites, "prism": prism, "first_p_sum": witness})
    prisms, others = expected
    require(
        histogram == Counter({(True, None): prisms, (False, 6): others}), (p, histogram)
    )
    return {
        "classes_by_size": counts,
        "prisms_without_p_sum": prisms,
        "others_by_minimum_support": {
            size: histogram[False, size] for size in range(6, 10)
        },
        "nines": examples,
    }


if __name__ == "__main__":
    expected = {3: (1, 0), 5: (2, 0), 7: (4, 3), 11: (7, 10)}
    print(
        json.dumps(
            {p: check(p, target) for p, target in expected.items()}, sort_keys=True
        )
    )
