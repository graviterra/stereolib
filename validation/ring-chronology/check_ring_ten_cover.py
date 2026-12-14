"""Local 34-point witness and the obstruction to completing its gauge orbit.

Fold each even ten-bit word modulo the all-ones word. An unfolded
difference carries a three-bit label in bits 10 through 12. Only
differences with matching labels enter the Hamming weight test.
"""

from collections import Counter, defaultdict
from collections.abc import Callable, Iterable, Iterator
from functools import cache
from itertools import combinations

GROUPS = (
    (0, 3, 5, 9, 17, 33, 65, 129),
    (30, 86, 278, 534),
    (111, 303, 359),
    (120, 312, 368),
    (170, 226, 674, 418),
    (180, 183, 189, 245, 693, 437),
    (204, 396, 452),
    (219, 411, 467),
)
ALL = (1 << 10) - 1
W = {x for x in range(512) if x.bit_count() % 2 == 0}


Shape = tuple[int, ...]
Permutation = tuple[int, ...]


def proj(v: int) -> int:
    x = v & ALL
    return min(x, ALL ^ x)


A = {proj(x) for group in GROUPS for x in group}


def bits(mask: int) -> Iterator[int]:
    while mask:
        bit = mask & -mask
        mask ^= bit
        yield bit.bit_length() - 1


def rank(rows: Iterable[int]) -> int:
    pivots = {}
    for row in rows:
        while row and row.bit_length() in pivots:
            row ^= pivots[row.bit_length()]
        if row:
            pivots[row.bit_length()] = row
    return len(pivots)


def check_anchors(rows: list[int]) -> None:
    # Work in a formal pair of parallel sections, allowing the actual
    # sections later to coincide. D anchors the ten independent columns.
    # The high bit distinguishes the second section.
    section = [x | (1 << 13) for x in rows]
    anchors = [(1 << i) ^ 1 for i in range(10)]
    combined = anchors + section

    def check(points: list[int]) -> int:
        # Differences of pairs with the same projection generate exactly
        # the four-row relations. The last bit records affine parity.
        projected = [proj(v) | (v & (1 << 13)) for v in points]
        relations = []
        representatives = {}
        for i, j in combinations(range(len(points)), 2):
            diff = projected[i] ^ projected[j]
            row = (1 << i) ^ (1 << j)
            direction = points[i] ^ points[j]
            earlier, lift = representatives.setdefault(diff, (row, direction))
            if lift != direction:
                raise AssertionError("Inconsistent lifts of one projected difference")
            relations.append(row ^ earlier)
        dimension = len(points) - rank(relations)
        if dimension != rank(v | (1 << 14) for v in points):
            raise AssertionError(
                "The supplied lifts do not realize the full four-relation quotient"
            )
        return dimension

    if check(section) != 13:
        raise AssertionError("Unexpected section rank")
    if check(combined) != 14:
        raise AssertionError("Unexpected joint rank")
    if not all(GROUPS):
        raise AssertionError("Missing high label")


def allowed_pairs() -> tuple[set[int], set[int]]:
    rows = [x | a << 10 for a, group in enumerate(GROUPS) for x in group]
    if len(A) != 34 or len(rows) != 34 or not A <= W:
        raise AssertionError("Invalid folded witness")
    check_anchors(rows)
    # For each attainable sum and parity retain the fewest contributing rows.
    best = {(0, 0): 0}
    for x in rows:
        for (v, parity), n in best.copy().items():
            key = v ^ x, parity ^ 1
            best[key] = min(best.get(key, 99), n + 1)
    even = {v: n for (v, p), n in best.items() if not p}
    costs = [n + 10 - v.bit_count() for v, n in even.items() if v <= ALL]
    if min(costs) != 10:
        raise AssertionError("Shorter representation using anchor rows")
    if even[ALL] != 10:
        raise AssertionError("Unexpected section target length")

    # Every observed pair or edge of the initial ten fixes a lift.
    known = {}
    edges = {(1 << i) | (1 << j) for i, j in combinations(range(10), 2)}
    for v in edges | {x ^ y for x, y in combinations(rows, 2)}:
        if known.setdefault(proj(v), v) != v:
            raise AssertionError("Conflicting pair lifts")
    missing = W - set(known) - {0}
    if len(missing) != 8:
        raise AssertionError("Unexpected number of missing directions")
    if any(x ^ y in missing for x, y in combinations(missing, 2)):
        raise AssertionError("Missing directions contain a binary line")

    # A pair from another section of size >=17 belongs to the same
    # 4-dimensional kernel family since each vertex misses at most 8
    # incident known differences. Each additional label must be compatible
    # with all even sums of the same label above.
    options = set(known.values())
    for w in missing:
        for a in range(1, 8):
            for x in (w, w ^ ALL):
                v = x | a << 10
                if all(
                    (v ^ t).bit_count() <= 2 + n
                    for t, n in even.items()
                    if t >> 10 == a and n <= 6
                ):
                    options.add(v)
    if len(options) != 279:
        raise AssertionError("Unexpected number of compatible pair lifts")
    print(
        "Lift dimensions 13 and 14, target length 10, missing directions",
        len(missing),
        "allowed lifts",
        len(options),
        flush=True,
    )
    return missing, options


def large_sections(options: set[int]) -> set[Shape]:
    # Translate one point to zero. The other points form a clique on
    # options. Enumerate maximal cliques meeting the size threshold.
    vertices = sorted(options)
    neighbors = [
        sum(1 << j for j, y in enumerate(vertices) if x ^ y in options)
        for x in vertices
    ]

    def color_bound(mask):
        # Greedily remove independent sets. A clique uses at most one
        # vertex of each such set.
        n = 0
        while mask:
            n += 1
            choices = mask
            while choices:
                i = (choices & -choices).bit_length() - 1
                mask ^= 1 << i
                choices = choices & mask & ~neighbors[i]
        return n

    def extend(pool, earlier, size):
        # Bron-Kerbosch with a pivot. Size includes the origin.
        if size + pool.bit_count() < 17:
            return
        if not pool:
            if not earlier:
                yield ()
            return
        if size + color_bound(pool) < 17:
            return
        pivot = max(
            bits(pool | earlier), key=lambda i: (neighbors[i] & pool).bit_count()
        )
        for i in bits(pool & ~neighbors[pivot]):
            pool ^= 1 << i
            for row in extend(pool & neighbors[i], earlier & neighbors[i], size + 1):
                yield (vertices[i],) + row
            earlier |= 1 << i

    families = set()
    for clique in extend((1 << len(vertices)) - 1, 0, 1):
        points = {0} | {proj(v) for v in clique}
        if len(points) != len(clique) + 1:
            raise AssertionError("Projection identified two clique vertices")
        families.add(min(tuple(sorted(x ^ y for y in points)) for x in points))
    if max(map(len, families)) != 36:
        raise AssertionError("Unexpected largest clique size")
    return families


def covers(families: set[Shape], m: int, cutoff: int) -> tuple[list[int], list[int]]:
    # Work in W / <m>. Each actual section is contained in some candidate
    # after translation. Larger candidates only make the cover easier.
    def quotient(x):
        return min(x, x ^ m)

    universe = {quotient(x) for x in W}
    outside = sorted(universe - {quotient(x) for x in A})
    index = {x: i for i, x in enumerate(outside)}
    sets = set()
    for shape in families:
        points = {quotient(x) for x in shape}
        for v in universe:
            mask = sum(1 << index[y] for x in points if (y := quotient(x ^ v)) in index)
            if mask.bit_count() >= cutoff:
                sets.add(mask)
    return sorted(sets, key=lambda mask: (-mask.bit_count(), mask)), outside


def three_sets(sets: list[int], uncovered: int, k: int = 3) -> bool:
    # Even two full 36-point sets leave 22 of the 94 points uncovered.
    if k == 0:
        return not uncovered
    for i, mask in enumerate(sets):
        if k * mask.bit_count() < uncovered.bit_count():
            break
        if three_sets(sets[i + 1 :] if k > 1 else [], uncovered & ~mask, k - 1):
            return True
    return False


def symmetries(
    sets: list[int], outside: list[int]
) -> tuple[set[Permutation], Callable[[int, Permutation], int]]:
    # The test below verifies all these proposed automorphisms on the
    # actual covering family. Failure of a proposed symmetry is an error.
    index = {x: i for i, x in enumerate(outside)}
    identity = tuple(range(len(outside)))
    permutations = {identity}
    generators = []
    for swaps in (((3, 6),), ((2, 4), (5, 7)), ((0, 1), (5, 7)), ((2, 5), (4, 7))):
        perm = list(range(10))
        for a, b in swaps:
            perm[a], perm[b] = perm[b], perm[a]
        generators.append(
            tuple(
                index[proj(sum(1 << perm[j] for j in bits(x ^ 1)) ^ 1)] for x in outside
            )
        )
    todo = [identity]
    while todo:
        p = todo.pop()
        for q in generators:
            r = tuple(q[x] for x in p)
            if r not in permutations:
                permutations.add(r)
                todo.append(r)

    def move(mask, p):
        return sum(1 << p[j] for j in bits(mask))

    family = set(sets)
    for p in generators:
        if tuple(sorted(p)) != identity:
            raise AssertionError("Invalid permutation")
        if {move(mask, p) for mask in sets} != family:
            raise AssertionError("Generator does not preserve the covering family")
    return permutations, move


def seven_sets(sets: list[int], outside: list[int]) -> bool:
    # Choose the next set by largest NEW contribution, breaking ties by
    # index. Discard candidates already passed in this ranking. A last
    # unknown section of <=16 points may cover ANY <=16-point remainder.
    automorphisms, move = symmetries(sets, outside)
    n = len(outside)
    if n != 222 or len(automorphisms) != 16:
        raise AssertionError("Unexpected residual or symmetry group size")
    counts = Counter(map(int.bit_count, sets))
    end = {d: sum(c for m, c in counts.items() if m >= d) for d in range(17, 37)}
    prefixes = {d: (1 << k) - 1 for d, k in end.items()}
    contains = [0] * n
    for i, mask in enumerate(sets):
        for j in bits(mask):
            contains[j] |= 1 << i

    @cache
    def survives(i):
        # Each bucket gives candidates with at least d points outside
        # the single already chosen set i. Intersecting only gives a
        # preliminary filter. The union test below is exact.
        table = [0] * 37
        remaining = ~sets[i]
        for j in range(end[21]):
            size = (sets[j] & remaining).bit_count()
            if size >= 21:
                table[size] |= 1 << j
        for size in range(36, 21, -1):
            table[size - 1] |= table[size]
        return table

    calls = Counter()

    def search(chosen, uncovered, excluded, cap):
        k = 7 - len(chosen)
        calls[k] += 1
        size = uncovered.bit_count()
        need = (size + k - 1) // k
        # Even after five 36-point sets, 42 points remain.
        if k < 2 or need < 21:
            raise AssertionError("Invalid cover search bound")
        if need > cap:
            return False
        options = prefixes[need] & ~excluded
        for i in chosen:
            options &= survives(i)[need]
            if not options:
                return False
        if k == 2:
            for i in bits(options):
                left = uncovered & ~sets[i]
                left_size = left.bit_count()
                if left_size > size - need:
                    continue
                if left_size <= 16:
                    return True
                candidates = prefixes[left_size]
                for j in bits(left):
                    candidates &= contains[j]
                    if not candidates:
                        break
                if candidates:
                    return True
            return False
        buckets = defaultdict(list)
        for i in bits(options):
            new = (uncovered & sets[i]).bit_count()
            if need <= new <= cap:
                buckets[new].append(i)
        for new in range(cap, need - 1, -1):
            for i in buckets[new]:
                excluded |= 1 << i
                if search(chosen + (i,), uncovered & ~sets[i], excluded, new):
                    return True
        return False

    # Among all covers choose one containing the earliest possible
    # candidate. That candidate must be first in its symmetry orbit.
    universe = (1 << n) - 1
    seen = set()
    for i, mask in enumerate(sets[: end[32]]):
        if mask in seen:
            continue
        seen.update(move(mask, p) for p in automorphisms)
        if search((i,), universe & ~mask, (2 << i) - 1, mask.bit_count()):
            return True
    print("Calls by sets remaining", dict(sorted(calls.items())))
    return False


def main() -> None:
    missing, options = allowed_pairs()
    families = large_sections(options)
    print(
        "Maximal projected shapes",
        dict(sorted(Counter(map(len, families)).items())),
        flush=True,
    )
    for m in sorted(missing):
        sets, outside = covers(families, m, 22)
        if len(outside) != 94:
            raise AssertionError("Unexpected quotient size")
        if three_sets(sets, (1 << 94) - 1):
            raise RuntimeError(("Three-set cover possible", m))
        print("Excluded", m, len(sets), flush=True)
    sets, outside = covers(families, 0, 17)
    print("Remaining covering family", len(sets), flush=True)
    if seven_sets(sets, outside):
        raise RuntimeError("Seven-set cover possible")
    print("All gauge orbits excluded for the stated witness")


if __name__ == "__main__":
    main()
