"""Sharp numbers of fixed and adaptive relative multiplicity probes for the ideal cycle.

A relative probe d compares the unknown word w with w XOR d and reports the
number of optimal hydrogen masks at radius eight in the squared metric.
The adaptive experiment may branch on each answer. A fixed reference
compares w to a specified absolute word. We exhibit an upper bound only for
this second experiment. Neither experiment models a laboratory measurement.

The transfer matrices and their scope are in ring_ideal_exchange_audit.py.
All arithmetic here is integer. Run directly to replay the lower and upper
bounds. No optimizer or external package is needed.
"""

import json
from collections.abc import Iterator
from functools import lru_cache
from itertools import combinations
from math import comb

if __package__:
    from .ring_ideal_exchange_audit import check, count_eight
else:
    from ring_ideal_exchange_audit import check, count_eight

N = 12
MASK = (1 << N) - 1
WORDS = range(1 << (N - 1))
RELATIVE = (480, 1, 62, 264, 4, 2032, 1921)
REFERENCES = (458, 238, 2006, 483, 1976)


def rotate(x: int, k: int) -> int:
    return ((x << k) | (x >> (N - k))) & MASK


def changes(w: int) -> int:
    return w ^ rotate(w, N - 1)


def scope(d: int) -> int:
    """Only the source changes at these positions can affect a probe.

    A cut contributes P = diag(8,0). At other positions the two possible
    transfer matrices differ only at bottom right. Multiplying by P on
    either side removes that difference, also across the cyclic boundary.
    """
    cut = changes(d)
    return MASK ^ (cut | rotate(cut, 1) | rotate(cut, N - 1))


def subsets(s: int) -> Iterator[int]:
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & s


def symmetry(x: int, k: int) -> int:
    if k >= N:
        x = int(f"{x:012b}"[::-1], 2)
    return rotate(x, k % N)


def canonical(s: int) -> int:
    return min(symmetry(s, k) for k in range(2 * N))


def profiles() -> dict[int, dict[int, int]]:
    """Compare partitions explicitly on every attainable support pattern.

    Complementing either lift word preserves the multiplicity. The 2048
    representatives give exactly the even change patterns. Any subset of
    a probe's support can be made even by toggling one unused cut position.
    """
    inverse = {changes(w): w for w in WORDS}
    check(len(inverse) == len(WORDS), "changes do not index the classes")
    pool: dict[int, dict[int, int]] = {}
    for d in range(1, len(WORDS)):
        support = scope(d)
        if not support:
            continue
        cut = changes(d)
        readings = {}
        for t in subsets(support):
            w = inverse[t if t.bit_count() % 2 == 0 else t ^ (cut & -cut)]
            readings[t] = count_eight(w, w ^ d)
        labels = {x: i for i, x in enumerate(sorted(set(readings.values())))}
        normalized = {t: labels[x] for t, x in readings.items()}
        check(
            pool.setdefault(support, normalized) == normalized,
            "support partition mismatch",
        )
    # Every dihedral permutation of the change positions permutes the state
    # space and probe columns. Verify even the normalized response labels.
    for s, profile in pool.items():
        for k in range(2 * N):
            image = {symmetry(t, k): val for t, val in profile.items()}
            check(image == pool[symmetry(s, k)], "dihedral action")
    return pool


def planes(columns: list[bytes]) -> list[tuple[int, ...]]:
    width = max(max(column) for column in columns).bit_length()
    return [
        tuple(
            sum(1 << i for i, v in enumerate(row) if v >> b & 1) for b in range(width)
        )
        for row in zip(*columns, strict=True)
    ]


def constraints(columns: list[bytes]) -> list[int]:
    """Necessary clauses for separation, with one bit per possible probe.

    Each pair of words must be distinguished by some chosen probe. We
    use only small clauses for pruning and check every surviving design
    on the full state space. Discarding clauses cannot lose a solution.
    """
    signatures = planes(columns)
    short: dict[int, None] = {}
    for i, left in enumerate(signatures):
        for right in signatures[:i]:
            clause = 0
            for x, y in zip(left, right, strict=True):
                clause |= x ^ y
            if clause.bit_count() < 150:
                short[clause] = None
    keep: list[int] = []
    for c in sorted(short, key=int.bit_count):
        if not any(c & t == t for t in keep):
            keep.append(c)
    return keep


def positions(mask: int) -> Iterator[int]:
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def exclude_six(pool: dict[int, dict[int, int]]) -> dict[str, int]:
    """Enumerate six distinct nonconstant probes up to a first-column symmetry.

    Within an orbit the canonical representative is first. For a putative
    solution choose a column in its earliest orbit, map it to that first
    representative and keep only later columns. Repeated or constant
    probes cannot help. Any smaller solution could be padded to six.
    """
    supports = sorted(pool, key=lambda s: (-max(pool[s].values()), canonical(s), s))
    columns = [bytes(pool[s][changes(w) & s] for w in WORDS) for s in supports]
    clauses = constraints(columns)
    n = len(columns)
    check(n >= 6, "padding requires six distinct columns")
    available = (1 << n) - 1
    pending = (1 << len(clauses)) - 1
    missed = [
        sum(1 << i for i, c in enumerate(clauses) if not c >> u & 1) for u in range(n)
    ]

    # The final two choices fit in a single bitset of unordered pairs.
    pairs = list(combinations(range(n), 2))
    all_pairs = (1 << len(pairs)) - 1
    touch = [0] * n
    for index, (a, b) in enumerate(pairs):
        touch[a] |= 1 << index
        touch[b] |= 1 << index

    def incident(mask: int) -> int:
        result = 0
        for i in positions(mask):
            result |= touch[i]
        return result

    omit = [all_pairs ^ x for x in touch]
    cover = [incident(c) for c in clauses]
    nodes = [0] * 5
    survivors = 0

    def visit(chosen: tuple[int, ...], free: int, unhit: int, last_two: int) -> None:
        nonlocal survivors
        nodes[len(chosen)] += 1
        if len(chosen) == 4:
            # Intersect allowed pairs with those hitting each remaining
            # clause. Then check injectivity, even on the discarded clauses.
            while unhit and last_two:
                bit = unhit & -unhit
                unhit ^= bit
                last_two &= cover[bit.bit_length() - 1]
            for j in positions(last_two):
                survivors += 1
                design = chosen + pairs[j]
                answers = zip(*(columns[k] for k in design), strict=True)
                check(len(set(answers)) < len(WORDS), "found a separating six-set")
            return
        # Every completion must pick a column of each uncovered clause.
        # Choose a short branch list from the first nine remaining clauses.
        options = free
        for i, row in enumerate(positions(unhit)):
            if i >= 9:
                break
            hits = free & clauses[row]
            if not hits:
                return
            if hits.bit_count() < options.bit_count():
                options = hits
        # Split by the first selected option. Earlier options are unavailable
        # in later branches, including when filling the last two slots.
        for j in positions(options):
            free ^= 1 << j
            last_two &= omit[j]
            visit((*chosen, j), free, unhit & missed[j], last_two)

    for i, s in enumerate(supports):
        if s == canonical(s):
            earlier = (1 << (i + 1)) - 1
            visit(
                (i,),
                available ^ earlier,
                pending & missed[i],
                all_pairs ^ incident(earlier),
            )
    return {
        "probe_columns": n,
        "six_sets_before_symmetry": comb(n, 6),
        "initial_orbits": nodes[1],
        "pruning_clauses": len(clauses),
        "four_column_nodes": nodes[4],
        "full_signature_checks": survivors,
        "separating_six_sets": 0,
    }


def decisions(pool: dict[int, dict[int, int]], adjacent: int | None) -> dict[str, int]:
    """Solve subtrees by exhaustive finite minimax on reply fibers.

    In the lower bound we may restrict the unknown words arbitrarily.
    For a given first probe, one impossible fiber suffices. Restrictions
    by number of consecutive changes are closed under the symmetries.
    """
    supports = sorted(pool, key=lambda s: -max(pool[s].values()))
    states = [
        changes(w)
        for w in WORDS
        if adjacent is None
        or (changes(w) & rotate(changes(w), 1)).bit_count() <= adjacent
    ]
    columns = [bytes(pool[s][x & s] for x in states) for s in supports]
    signature = planes(columns)
    parts = []
    for column in columns:
        buckets: dict[int, int] = {}
        for i, v in enumerate(column):
            buckets[v] = buckets.get(v, 0) | (1 << i)
        parts.append(sorted(buckets.values(), key=int.bit_count, reverse=True))
    arity = max(map(len, parts))
    universe = (1 << len(states)) - 1

    def one(group: int) -> bool:
        # A single column must distinguish every pair in this bucket.
        options = (1 << len(columns)) - 1
        for i, j in combinations(positions(group), 2):
            distinct = 0
            for x, y in zip(signature[i], signature[j], strict=True):
                distinct |= x ^ y
            options &= distinct
            if not options:
                return False
        return True

    @lru_cache(maxsize=100_000)
    def possible(group: int, depth: int) -> bool:
        if group.bit_count() <= 1:
            return True
        if group.bit_count() > arity**depth:
            return False
        if depth == 1:
            return one(group)
        cap = arity ** (depth - 1)
        for column in parts:
            replies = []
            for bucket in column:
                child = bucket & group
                if child == group or child.bit_count() > cap:
                    break
                if child.bit_count() > 1:
                    replies.append(child)
            else:
                if all(
                    possible(t, depth - 1)
                    for t in sorted(replies, key=int.bit_count, reverse=True)
                ):
                    return True
        return False

    if adjacent is None:
        groups = [universe]
        for probe in OPENING:
            column = parts[supports.index(scope(probe))]
            groups = [g & b for g in groups for b in column if g & b]
        check(
            sum(g.bit_count() for g in groups) == len(WORDS),
            "opening does not partition",
        )
        check(
            all(possible(g, 3) for g in groups if g.bit_count() > 1), "missing subtree"
        )
        details = {
            "opening_buckets": len(groups),
            "largest_bucket": max(map(int.bit_count, groups)),
        }
    else:
        # The two orbits with two separate two-site runs need the larger
        # subdomain. Every other first column fails on isolated changes.
        reps = [
            i
            for i, s in enumerate(supports)
            if s == canonical(s) and (s in (99, 195)) == bool(adjacent)
        ]
        for i in reps:
            check(any(not possible(b, 4) for b in parts[i]), "five may suffice")
        details = {
            "states": len(states),
            "max_replies": arity,
            "first_orbits": len(reps),
        }
    possible.cache_clear()
    return details


OPENING = (2047, 256, 60)


def audit() -> dict[str, object]:
    relative = {tuple(count_eight(w, w ^ d) for d in RELATIVE) for w in WORDS}
    fixed = {tuple(count_eight(w, v) for v in REFERENCES) for w in WORDS}
    censored = {tuple(8**12 if a == 1 else a for a in row) for row in fixed}
    check(len(relative) == len(fixed) == len(censored) == len(WORDS), "upper bound")
    pool = profiles()
    lower = exclude_six(pool)
    restricted = [decisions(pool, k) for k in (0, 1)]
    check(
        sum(t["first_orbits"] for t in restricted) == lower["initial_orbits"],
        "incomplete adaptive search",
    )
    adaptive = decisions(pool, None)
    return {
        "word_classes": len(WORDS),
        "relative": {
            "probes": RELATIVE,
            "signatures": len(relative),
            "minimum": len(RELATIVE),
            "lower": lower,
        },
        "adaptive_relative": {
            "minimum": 6,
            "opening": OPENING,
            "upper": adaptive,
            "lower": restricted,
        },
        "fixed_reference": {
            "references": REFERENCES,
            "signatures": len(fixed),
            "replacing_one_by_8_pow_12": len(censored),
            "upper_bound": len(REFERENCES),
        },
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2))
