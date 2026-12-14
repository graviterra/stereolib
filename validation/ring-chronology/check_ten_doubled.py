"""Upper-bound the ten-site doubled profile under the rank-gap hypothesis.

No external packages or files. Bit indices start at zero. All checks execute
also with python -O. The two seven-dimensional coordinates are the quotient
on singletons, then the even masks on doubled arms. See paired-doubled.tex for the proof.
"""

import json
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

ALL = (1 << 20) - 1
SINGLES = (1 << 12) - 1
VECTORS = range(16)
FIBER = range(128)
THRESHOLD = 256
PROFILES = ((0, 1, 2, 3), (0, 1, 6, 7))


def check(condition, message):
    if not condition:
        raise ValueError(message)


def parity(word):
    return word.bit_count() & 1


def polar(x):
    """The functional B(x,-), in the standard dot-product coordinates."""
    return x ^ (15 if parity(x) else 0)


def q(x):
    return (x.bit_count() // 2) & 1


D = frozenset(x for x in VECTORS if not q(x))


def basis(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return tuple(pivots.values())


def span(rows):
    space = [0]
    for row in rows:
        space += [x ^ row for x in space]
    return tuple(space)


def symplectic():
    """Enumerate all B-preserving basis images. Check the induced action on D."""
    for images in permutations(range(1, 16), 4):
        if all(parity(polar(x) & y) for x, y in combinations(images, 2)):
            linear = span(images)
            check(len(set(linear)) == 16, "singular action")
            # linear acts on labels. The contragredient on W is p^-1 linear p.
            target = [polar(linear[polar(i)]) for i in D]
            check(any({x ^ c for x in target} == D for c in D), "D not translated")
            yield linear


def subspaces(n, k):
    """Split by the top bit. For a new generator take the minimum of its coset."""
    if k < 0 or k > n:
        return
    if not k:
        yield (0,)
        return
    yield from subspaces(n - 1, k)
    for small in subspaces(n - 1, k - 1):
        for x in range(1 << (n - 1), 1 << n):
            if all(x <= (x ^ y) for y in small):
                yield small + tuple(x ^ y for y in small)


def representatives(group, k):
    spaces = {tuple(sorted(y)) for y in subspaces(7, k)}
    check(
        len(spaces) == (1, 127, 2667, 11811, 11811, 2667, 127, 1)[k],
        "incorrect subspace count",
    )
    result = []
    for rep in sorted(spaces):
        if rep not in spaces:
            continue
        result.append(rep)
        orbit = {tuple(sorted(g[x] for x in rep)) for g in group}
        check(rep in orbit and orbit <= spaces, "invalid orbit partition")
        spaces -= orbit
    check(not spaces, "uncovered subspace")
    return result


def even_eight(d):
    return d | (parity(d) << 7)


def swaps():
    # The two copies of each doubled label are consecutive.
    for f in VECTORS:
        action = []
        for d in FIBER:
            v = even_eight(d)
            for i in range(4):
                if f >> i & 1 and parity(v & (3 << (2 * i))):
                    v ^= 3 << (2 * i)
            action.append(v & 127)
        yield action


class Coordinates:
    def __init__(self, plane):
        self.plane = plane
        single = [v for v in VECTORS if v not in plane]
        # Choose five actual independent labels, the remaining seven are free.
        fixed = []
        for v in single:
            if len(basis([16 | w for w in fixed + [v]])) > len(fixed):
                fixed.append(v)
        check(len(fixed) == 5, "singleton labels do not affinely span")
        single = fixed + [v for v in single if v not in fixed]
        self.labels = single + [v for v in plane for _ in range(2)]
        self.W = [
            sum(parity(v & x) << j for j, v in enumerate(self.labels)) for x in VECTORS
        ]
        self.clear = {
            (z ^ r) & 31: (z ^ r, x) for x, z in enumerate(self.W) for r in (0, ALL)
        }
        check(len(self.clear) == 32, "interpolation failed")
        self.affine = [ALL] + [self.W[i] for i in (1, 2, 4, 8)]
        self.mixed = []
        while single:
            self.mixed.append(
                sum(1 << j for j, v in enumerate(self.labels) if v ^ single[0] in plane)
            )
            single = [v for v in single if v ^ single[0] not in plane]
        check(len(self.mixed) == 3, "singleton cells")

    def reduce(self, word):
        # Coordinates of a mask mod affine functions, and x in its W-coset.
        shift, x = self.clear[word & 31]
        raw = word ^ shift
        return (raw >> 5) & 127, (raw >> 12) & 127, x

    def actions(self, linear_group):
        single = self.labels[:12]
        group = []
        for linear in linear_group:
            if {linear[v] for v in self.plane} != set(self.plane):
                continue
            for t in self.plane:
                images = [1 << single.index(linear[v] ^ t) for v in single[5:]]
                act = tuple(self.reduce(z)[0] for z in span(images))
                check(len(set(act)) == 128, "singular singleton action")
                group.append(act)
        return group


@cache
def excess(edges):
    """Maximum permitted points minus one. Test the triple law from each root."""
    if not edges:
        return 0
    neighbors = [[] for _ in VECTORS]
    for x, y in edges:
        neighbors[x].append(y)
        neighbors[y].append(x)

    def maximum(root, choices):
        best = 0
        for i, v in enumerate(choices):
            rest = [
                w
                for w in choices[i + 1 :]
                if w in neighbors[v] and parity(polar(v ^ root) & (w ^ root))
            ]
            best = max(best, 1 + maximum(root, rest))
        return best

    return max(maximum(x, [y for y in row if y > x]) for x, row in enumerate(neighbors))


def edge_lists(c):
    """For each mask store all allowed pairs with witnesses for the two cuts."""
    rows = [[[] for _ in FIBER] for _ in FIBER]
    for i, j in combinations(sorted(D), 2):
        u, p = i ^ j, polar(i ^ j)
        groups = []
        for v in VECTORS:
            if v >= v ^ p:
                continue
            # f=z+i. Normalize the two possible extensions on this group by
            # toggling f on the v+p side. Require both bits on the group.
            positions = [1 << r for r, w in enumerate(c.labels) if w in (v, v ^ p)]
            upper = sum(1 << r for r, w in enumerate(c.labels) if w == v ^ p)
            groups.append(
                tuple(
                    (bits ^ upper, bits, sum(positions))
                    for bits in span(positions)[1:-1]
                )
            )
        for options in product(*groups):
            f = sum(item[0] for item in options)
            if f & 1 or parity(f) or parity(f & c.W[u]):
                continue
            s, d, x = c.reduce(f ^ c.W[i])
            if x > x ^ u:
                continue
            proj, k, _ = c.reduce(f & c.W[u])
            removed = added = 0
            if p not in c.plane:
                for _, bits, mask in options:
                    if mask.bit_count() == 3:
                        new = bits if bits.bit_count() == 1 else mask ^ bits
                        if new & ~SINGLES:
                            removed |= mask & SINGLES
                            added |= new
            rows[s][d].append(((x, x ^ u), proj, k, removed, added))
    for row in rows:
        for options in row:
            check(len({item[0] for item in options}) == len(options), "repeated edge")
    return rows


def weight(row, keep):
    return [
        excess(
            tuple(
                edge
                for edge, proj, k, removed, added in options
                if keep(d, proj, k, removed, added)
            )
        )
        for d, options in enumerate(row)
    ]


def cosets(K):
    return [tuple(k ^ x for k in K) for x in FIBER if all(x <= (x ^ k) for k in K)]


def best(weights, fibers):
    return max(sum(weights[d] for d in block) for block in fibers)


def refined(c, edges, S, K, fibers, rank_test):
    """Recompute admissible pairs using projected gluing and, optionally, rank."""
    present = set(S)
    kernel = set(K)
    single_basis = c.affine + [x << 5 for x in basis(S)]
    kernel_basis = [even_eight(d) << 12 for d in basis(K)]

    @cache
    def allowed(removed, added):
        retained = SINGLES ^ removed
        r = len(basis(w & retained for w in single_basis))
        r += len(basis(w & added for w in kernel_basis))
        return r <= len(single_basis)

    def keep(d, proj, k, removed, added):
        if proj not in present or (not proj and k not in kernel):
            return False
        if s == proj and d ^ k not in kernel:
            return False
        return not rank_test or not removed or allowed(removed, added)

    caps = {}
    for s in S:
        w = weight(edges[s], keep)
        caps[s] = best(w, fibers if s else [K])
    return caps


def finish(c, S, K, caps, initial, fibers):
    """Use linearity of one duplicate disparity to bound all remaining cases."""
    check(
        len(K) == 4 and all(not parity(s) for s in S) and len(S) == 64,
        "unexpected projection",
    )
    check(
        all(not parity(even_eight(k) & (3 << i)) for k in K for i in (0, 2, 4, 6)),
        "kernel changes a disparity",
    )
    odd = [s for s in S if any(parity((s << 5) & cell) for cell in c.mixed)]
    check(len(odd) == 48, "odd singleton classes")
    # Independently verify the last two per-class bounds before either cut.
    pair = next(
        3 << i for i in (0, 2, 4, 6) if any(even_eight(k) & (3 << i) for k in K)
    )
    for s in odd:
        check(max(initial[s]) <= 1, "odd class has multiple edges at one point")
        equal = [d for d in fibers if not parity(pair & even_eight(d[0]))]
        check(best(initial[s], equal) <= 2, "duplicate equality cost")
    # At most 32 odd classes allow four, all other odd classes allow two.
    return sum(caps[s] for s in S if s not in odd) + 32 * 4 + 16 * 2


def run(c, group, swap_group):
    edges = edge_lists(c)
    initial = [weight(row, lambda *_: True) for row in edges]
    result = {
        "plane": c.plane,
        "group": len(group),
        "mask_histogram": dict(Counter(w for row in initial for w in row)),
        "cases": [],
    }
    for k in range(1, 8):
        projections = representatives(group, 8 - k)
        kernels = representatives(swap_group, k)
        maxima, counts = [0] * 4, [0] * 4
        for K in kernels:
            fibers = cosets(K)
            caps = [best(row, fibers if s else [K]) for s, row in enumerate(initial)]
            for S in projections:
                value = sum(caps[s] for s in S)
                maxima[0] = max(maxima[0], value)
                if value < THRESHOLD:
                    continue
                counts[0] += 1
                for step in (1, 2):
                    upper = refined(c, edges, S, K, fibers, rank_test=step == 2)
                    value = sum(upper.values())
                    maxima[step] = max(maxima[step], value)
                    if value < THRESHOLD:
                        break
                    counts[step] += 1
                else:
                    value = finish(c, S, K, upper, initial, fibers)
                    maxima[3] = max(maxima[3], value)
                    counts[3] += int(value >= THRESHOLD)
        check(not counts[3], "profile survived all bounds")
        result["cases"].append([k, len(projections), len(kernels), maxima, counts])
    return result


def check_report(result, index):
    """Independent tabulation from the quotient-first calculation."""
    expected = [
        [
            (218, 0, 0, 0, 0, 0, 0),
            (273, 273, 273, 241, 103, 35, 35),
            (360, 248, 0, 0, 398, 0, 0),
            (304, 253, 0, 0, 289, 0, 0),
            (300, 233, 0, 0, 207, 0, 0),
            (308, 240, 0, 0, 48, 0, 0),
            (285, 273, 101, 0, 4, 1, 0),
        ],
        [
            (208, 0, 0, 0, 0, 0, 0),
            (268, 260, 260, 228, 90, 35, 35),
            (340, 236, 0, 0, 422, 0, 0),
            (307, 249, 0, 0, 439, 0, 0),
            (316, 274, 250, 0, 1599, 15, 0),
            (396, 300, 252, 0, 396, 48, 0),
            (402, 336, 224, 0, 6, 5, 0),
        ],
    ]
    counts = [(11940, 3777, 626, 24, 17), (11604, 4023, 716, 24, 17)]
    check(result["group"] == (144, 192)[index], "group size")
    check(
        result["mask_histogram"]
        == dict(zip((0, 1, 2, 3, 5), counts[index], strict=True)),
        "mask histogram",
    )
    projections = [(1, 9, 57, 171, 171, 57, 9), (1, 11, 68, 192, 192, 68, 11)]
    kernels = (40, 442, 1470, 1470, 442, 40, 1)
    check(len(result["cases"]) == 7, "kernel dimensions")
    for i, (k, s, d, maxima, survivors) in enumerate(result["cases"]):
        check(
            (k, s, d) == (i + 1, projections[index][i], kernels[i]),
            "representative counts",
        )
        check(tuple(maxima + survivors) == expected[index][i] + (0,), "stage counts")


def main():
    sym = tuple(symplectic())
    check(len(sym) == 720, "symplectic order")
    planes = [{tuple(sorted(g[v] for v in P)) for g in sym} for P in PROFILES]
    check(
        len(planes[0]) == 20
        and len(planes[1]) == 15
        and planes[0] | planes[1] == {tuple(sorted(L)) for L in subspaces(4, 2)},
        "missing duplicate plane orbit",
    )
    results = []
    for index, plane in enumerate(PROFILES):
        c = Coordinates(plane)
        report = run(c, c.actions(sym), tuple(swaps()))
        check_report(report, index)
        results.append(report)
    print(json.dumps(results))


if __name__ == "__main__":
    main()
