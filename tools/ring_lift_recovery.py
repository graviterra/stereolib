"""Recover unique even ring lifts from a full-sign oracle, up to reversal.

Signs are bits (one means negative), numbered 2*i and 2*i+1 at site i.
A query supplies an even n-bit reading. The caller promises that its oracle
returns one of the two antipodal lifts in a fixed real homogeneous section
for every such reading and that no odd reading occurs. The fast method
additionally requires a valid upper bound on the number of unsubdivided
sites. These promises cannot be certified from the sampled rows alone.
"""

from collections import defaultdict
from collections.abc import Callable
from dataclasses import dataclass
from math import gcd, isqrt
from random import Random


def positions(bits: int):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits ^= low


def reading(signs: int, n: int) -> int:
    changes = signs ^ (signs >> 1)
    return sum(((changes >> (2 * i)) & 1) << i for i in range(n))


def _agree(row: int, link: int) -> bool:
    return row & link in (0, link)


def _paths(n: int, links: set[int]) -> tuple[tuple[int, ...], ...]:
    """Each entry lists the incoming arm at consecutive sites of a path."""
    partner = {}
    for link in links:
        a, b = positions(link)
        if a in partner or b in partner or a // 2 == b // 2:
            raise ValueError("Links must be disjoint and between different sites")
        partner[a], partner[b] = b, a
    starts = [i for i in range(2 * n) if i not in partner] or [0]
    seen, paths = set(), []
    for a in starts:
        if a // 2 in seen:
            continue
        path = []
        while a // 2 not in seen:
            seen.add(a // 2)
            path.append(a)
            if a ^ 1 not in partner:
                break
            a = partner[a ^ 1]
        paths.append(tuple(path))
    if len(seen) != n:
        raise ValueError("A proper cycle violates uniqueness")
    return tuple(paths)


@dataclass(frozen=True)
class LiftSpace:
    """A decoder up to reversal. Fast mode can retain free links inside the
    endpoint table, so links need not list every freely reversible pair.
    """

    n: int
    origin: int
    paths: tuple[tuple[int, ...], ...]
    endpoints: dict[int, int]
    links: frozenset[int]
    dimension: int
    queries: tuple[int, ...]
    rank_queries: int
    rejected_links: int

    def lift(self, word: int) -> int:
        if word < 0 or word >= 1 << self.n or word.bit_count() % 2:
            raise ValueError("An even reading on these sites is required")
        coarse = 0
        for j, path in enumerate(self.paths):
            for arm in path:
                coarse ^= ((word >> (arm // 2)) & 1) << j
        ends = self.endpoints[coarse]
        signs = self.origin
        for j, path in enumerate(self.paths):
            bit = (ends >> (2 * j)) & 1
            for arm in path:
                signs ^= bit << arm
                bit ^= (word >> (arm // 2)) & 1
                signs ^= bit << (arm ^ 1)
        return signs


def _endpoint_span(samples: set[int], paths: tuple[tuple[int, ...], ...]):
    """Enumerate antipodal sign points in the real span on exposed arms."""
    indices = [arm for p in paths for arm in (p[0], p[-1] ^ 1)]
    # Integer row reduction. Each pivot column belongs only to its own row.
    pivots = {}

    def eliminate(a, b, j):
        v = [b[j] * x - a[j] * y for x, y in zip(a, b, strict=True)]
        g = gcd(*v)
        return [x // g for x in v] if g > 1 else v

    for sample in sorted(samples):
        v = [1 - 2 * ((sample >> i) & 1) for i in indices]
        for j, b in pivots.items():
            if v[j]:
                v = eliminate(v, b, j)
        if not any(v):
            continue
        k = next(i for i, value in enumerate(v) if value)
        for j, b in pivots.items():
            if b[k]:
                pivots[j] = eliminate(b, v, k)
        pivots[k] = v
    # Test all pivot sign assignments, fixing the first pivot positive.
    scale = 1
    for j, b in pivots.items():
        scale *= abs(b[j]) // gcd(scale, b[j])
    rows = [[v * (scale // b[j]) for v in b] for j, b in pivots.items()]
    current = [sum(col) for col in zip(*rows, strict=True)]
    table = {}
    for index in range(1 << (len(rows) - 1)):
        if index:  # Gray code changes one sign outside the fixed pivot.
            k = (index & -index).bit_length()
            delta = 2 if index & (1 << k) else -2
            current = [x + delta * y for x, y in zip(current, rows[k], strict=True)]
        if any(abs(x) != scale for x in current):
            continue
        row = sum((x < 0) << i for i, x in enumerate(current))
        word = reading(row, len(paths))
        if word.bit_count() % 2 or word in table:
            raise ValueError("The inferred span violates the lift promises")
        table[word] = row
    return len(rows), table


def _groups(n: int, samples):
    by_column = defaultdict(list)
    for i in range(2 * n):
        signature = sum(((s >> i) & 1) << j for j, s in enumerate(samples))
        by_column[signature].append(i)
    return {
        (1 << a) | (1 << b)
        for group in by_column.values()
        if len(group) == 2
        for a, b in [group]
        if a // 2 != b // 2
    }


def _star(n: int, query) -> set[int]:
    rows = [query(1 ^ (1 << i)) for i in range(n)]
    full = (1 << (2 * n)) - 1
    links = set()
    for link in _groups(n, rows):
        i, j = (a // 2 for a in positions(link))
        if rows[i] ^ rows[j] in (link, full ^ link):
            links.add(link)
    return links


def _tests(links: list[int], bound: int):
    """Binary rows of a modular Vandermonde. Any <= bound columns are independent."""
    m = len(links)
    if m <= bound:
        yield from links
        return
    prime = m
    while any(prime % j == 0 for j in range(2, isqrt(prime) + 1)):
        prime += 1
    for k in range(bound):
        values = [pow(i, k, prime) for i in range(m)]
        for j in range(prime.bit_length()):
            test = sum(
                link for link, v in zip(links, values, strict=True) if (v >> j) & 1
            )
            if test:
                yield test


def _screen(n: int, query, bound: int, rng: Random):
    # A free link's sign relative to any outside arm is fair under a
    # uniform word, regardless of how the oracle orients each answer.
    samples = []
    for _ in range(n.bit_length() + 1):
        for _ in range(2 * n.bit_length() + 4):
            word = rng.getrandbits(n - 1) << 1
            samples.append(query(word | (word.bit_count() & 1)))
        links = _groups(n, samples)
        if n - len(links) <= bound:
            break
    else:
        # Guarantees termination even for a bad random stream.
        return _star(n, query), 0
    full = (1 << (2 * n)) - 1

    def accepts(signs):
        return query(reading(signs, n)) in (signs, full ^ signs)

    rejected = 0
    while True:
        failure = next(
            (x for x in _tests(sorted(links), bound) if not accepts(x)), None
        )
        if failure is None:
            return links, rejected
        # Change one contiguous block of the tested link list at a time.
        # No monotonicity is assumed. Only the two endpoint outcomes matter.
        block = [link for link in sorted(links) if link & failure]
        start = 0
        while len(block) > 1:
            mid = len(block) // 2
            trial = start | sum(block[:mid])
            if accepts(trial):
                start = trial
                block = block[mid:]
            else:
                block = block[:mid]
        links.remove(block[0])
        rejected += 1
        if rejected > bound:
            raise ValueError("More false links than the promised core bound")


def recover(
    n: int,
    oracle: Callable[[int], int],
    *,
    core_bound: int | None = None,
    seed: int | None = None,
) -> LiftSpace:
    """Without a bound, use exactly dim(V) probes. With a promised bound R,
    use randomized grouping and exact tests, with O(R² log n) expected probes.
    The exponential part of span completion is on the remaining endpoints.
    """
    if n < 2 or core_bound is not None and core_bound < 1:
        raise ValueError("Need at least two sites and a positive bound if supplied")
    cache = {}
    origin = oracle(0)
    if origin < 0 or origin >= 1 << (2 * n) or reading(origin, n):
        raise ValueError("Invalid zero lift")
    cache[0] = 0

    def query(x):
        if x not in cache:
            s = oracle(x)
            if s < 0 or s >= 1 << (2 * n) or reading(s, n) != x:
                raise ValueError("Invalid lift for requested reading")
            cache[x] = s ^ origin
        return cache[x]

    if core_bound is None:
        links, rejected = _star(n, query), 0
    else:
        links, rejected = _screen(n, query, min(n, core_bound), Random(seed))
    # Each certified common direction gives a sign point by flipping it at 0.
    # Keep this point even when later probes separate its two arms.
    certified = set(links)
    before = len(cache)
    while True:
        samples = certified.union(cache.values())
        links = {link for link in links if all(_agree(s, link) for s in samples)}
        paths = _paths(n, links)
        if len(links) == n:
            rank, table = 0, {0: 0}
        else:
            rank, table = _endpoint_span(samples, paths)
        missing = next(
            (
                i | (i.bit_count() & 1)
                for i in range(0, 1 << len(paths), 2)
                if i | (i.bit_count() & 1) not in table
            ),
            None,
        )
        if missing is None:
            return LiftSpace(
                n,
                origin,
                paths,
                table,
                frozenset(links),
                rank + len(links),
                tuple(cache),
                len(cache) - before,
                rejected,
            )
        x = sum(1 << (paths[j][0] // 2) for j in positions(missing))
        if x in cache:
            raise ValueError("A prior lift is missing from its own span")
        query(x)
