"""Count M11 representations of an oriented knot group with one meridian fixed.

The input is one cyclic Gauss word of (crossing ID, over, sign) triples, as in
ring_link_diagram.exact_diagram. At a positive crossing we use c=b^-1 a b,
where a and c are the incoming and outgoing under-arcs and b is the over-arc.
The source of the group generators and the 8_17 comparison is Michael Eisermann,
Pacific J. Math. 231 (2007), Examples 2.16 and 2.22, doi:10.2140/pjm.2007.231.305.
A Gauss word must come from a regular classical diagram for this interpretation.
"""
from collections.abc import Hashable, Iterable, Sequence
from functools import lru_cache
from itertools import combinations, product
from operator import index

import numpy as np

Event = tuple[Hashable, bool, int]
Relation = tuple[int, int, int, int]  # input under, over, output under, sign


def _cycle(letters: str) -> bytes:
    cycle = [ord(c) - ord("a") for c in letters]
    out = bytearray(range(11))
    for i, j in zip(cycle, cycle[1:] + cycle[:1]):
        out[i] = j
    return bytes(out)


@lru_cache(maxsize=1)
def _tables():
    """Generate M11 and its meridian conjugacy class from permutation products."""
    x, y = (_cycle(s) for s in ("abcdefghijk", "abcejikdghf"))
    identity = bytes(range(11))
    queue = [identity]
    seen = {identity}
    for g in queue:
        for gen in (x, y):
            h = bytes(g[i] for i in gen)
            if h not in seen:
                seen.add(h)
                queue.append(h)
    if len(queue) != 7920:
        raise ArithmeticError("wrong permutation group order")
    group = np.asarray([list(g) for g in queue], dtype=np.uint8)
    inv = np.argsort(group, axis=1).astype(np.uint8)
    rows = np.arange(len(group))[:, None]
    conjugates = inv[rows, np.frombuffer(x, np.uint8)[group]]
    colours = sorted({row.tobytes() for row in conjugates})
    lookup = {g: i for i, g in enumerate(colours)}
    if len(colours) != 720:
        raise ArithmeticError("wrong meridian conjugacy class size")
    perms = np.asarray([list(g) for g in colours], dtype=np.uint8)
    n = len(perms)
    forward = np.empty((n, n), dtype=np.int16)
    for j, b in enumerate(perms):
        # Row j acts by a -> b^-1 a b.
        table = np.argsort(b).astype(np.uint8)[perms[:, b]]
        forward[j] = [lookup[row.tobytes()] for row in table]
    backward = np.argsort(forward, axis=1).astype(np.int16)
    pinned = lookup[x]
    # Conjugation by x fixes the pinned meridian and acts on all solutions.
    # Enumerate the second free arc by orbits and retain their multiplicities.
    seen_colours: set[int] = set()
    orbits = []
    for i in range(n):
        if i not in seen_colours:
            j, size = i, 0
            while j not in seen_colours:
                seen_colours.add(j)
                size += 1
                j = int(forward[pinned, j])
            orbits.append((i, size))
    forward.flags.writeable = backward.flags.writeable = False
    return forward, backward, pinned, tuple(orbits)


def _relations(events: Iterable[Event]) -> tuple[Relation, ...]:
    crossing: dict[Hashable, dict] = {}
    arc = 0
    for key, over, sign in events:
        if not isinstance(over, (bool, np.bool_)):
            raise ValueError("over flag must be boolean")
        try:
            raw_sign = index(sign)
        except TypeError as exc:
            raise ValueError("crossing sign must be an integer +1 or -1") from exc
        if isinstance(sign, (bool, np.bool_)) or raw_sign not in (-1, 1):
            raise ValueError("crossing sign must be +1 or -1")
        record = crossing.setdefault(key, {"sign": int(sign)})
        if over in record or record["sign"] != sign:
            raise ValueError("inconsistent Gauss crossing")
        record[over] = arc
        if not over:
            arc += 1
    if any(True not in r or False not in r for r in crossing.values()):
        raise ValueError("crossings need one under and one over event")
    return tuple((r[False], r[True] % arc, (r[False] + 1) % arc, r["sign"])
                 for r in crossing.values())


def _propagate(known, relations: Sequence[Relation]):
    known = set(known)
    steps = []
    while True:
        before = len(known)
        for u, b, v, s in relations:
            if b in known:
                if u in known and v not in known:
                    known.add(v)
                    steps.append((u, b, v, s))
                elif v in known and u not in known:
                    known.add(u)
                    steps.append((v, b, u, -s))
        if len(known) == before:
            return known, steps


def _plan(relations: Sequence[Relation]):
    n = len(relations)
    # Try small generating systems first. Always fall back to a finite greedy
    # construction. This optimization changes only how the same equations run.
    for size in range(1, min(3, n) + 1):
        if n > 32 and size == 3:
            break
        for roots in combinations(range(n), size):
            known, steps = _propagate(roots, relations)
            if len(known) == n:
                return roots, steps
    keys: list[int] = []
    known: set[int] = set()
    while len(known) != n:
        best = max((i for i in range(n) if i not in known),
                   key=lambda i: len(_propagate((*keys, i), relations)[0]))
        keys.append(best)
        known, steps = _propagate(keys, relations)
    return tuple(keys), steps


def count_meridian_colourings(events: Iterable[Event]) -> int:
    """Return the exact fixed-meridian count for a single oriented knot diagram.

    All arc meridians are conjugate. Fixing x on any arc gives the same count:
    conjugation by the group distributes the unrestricted solutions uniformly
    among the 720 possible colours at each arc. The knot with no crossings has
    one solution. The worst-case enumeration grows exponentially with the
    number of freely chosen arcs.
    """
    relations = _relations(events)
    if not relations:
        return 1
    roots, steps = _plan(relations)
    forward, backward, pinned, orbits = _tables()
    signs = {1: forward, -1: backward}
    n = len(forward)
    total = 0

    def count(assignments, batch_size):
        colours = dict(zip(roots, assignments, strict=True))
        for u, b, v, s in steps:
            colours[v] = signs[s][colours[b], colours[u]]
        passed = np.ones(batch_size, dtype=bool)
        for u, b, v, s in relations:
            passed &= signs[s][colours[b], colours[u]] == colours[v]
        return int(np.count_nonzero(passed))

    if len(roots) == 1:
        return count((pinned,), 1)
    if len(roots) == 2:
        return sum(weight * count((pinned, second), 1) for second, weight in orbits)
    last_arc = np.arange(n, dtype=np.int16)
    for second, weight in orbits:
        for middle in product(range(n), repeat=len(roots) - 3):
            total += weight * count((pinned, second, *middle, last_arc), n)
    return total
