"""Compare oriented classical knot diagrams without identifying spatial mirrors.

The optional unrestricted search is a reference algorithm. The finite default
budgets return an exception (unknown), never an unsupported inequality.
"""

from collections import deque
from itertools import product
import regina


class Inconclusive(RuntimeError):
    """A user-selected work limit was reached."""


def signature(k):
    return k.sig(False, False, True)


def classical(k):
    if k.countComponents() != 1 or not k.isClassical():
        raise ValueError("expected one classical oriented knot")


def neighbours(k):
    """All moves on a connected classical diagram on the oriented sphere.

    Regina represents a type-II addition on one arc by two type-I moves.
    """
    crossings = list(k.crossings())
    arcs = [c.strand(s) for c in crossings for s in (0, 1)] or [regina.StrandRef()]
    for c in crossings:
        for nxt in (k.withR1(c), k.withR2(c), k.withR3(c, 0), k.withR3(c, 1)):
            if nxt is not None:
                yield nxt
    for arc, side, sign in product(arcs, (0, 1), (-1, 1)):
        nxt = k.withR1(arc, side, sign)
        if nxt is not None:
            yield nxt
    for a, sa, b, sb in product(arcs, (0, 1), arcs, (0, 1)):
        if a != b:
            nxt = k.withR2(a, sa, b, sb)
            if nxt is not None:
                yield nxt


def tower_reached(depth, n):
    """Test depth >= 2*tower(n,H), using floor logarithms. Never build the tower.

    H = 2^(4,000,000 * max(n,1)) dominates the published c^n.
    """
    x = depth // 2
    count = 0
    while True:
        if count.bit_length() > 4_000_000 * max(n, 1):
            return x >= n
        if x < 2:
            return False
        x = x.bit_length() - 1
        count += 1


ATLAS_817_PD = (
    (6, 2, 7, 1),
    (14, 8, 15, 7),
    (8, 3, 9, 4),
    (2, 13, 3, 14),
    (12, 5, 13, 6),
    (4, 9, 5, 10),
    (16, 12, 1, 11),
    (10, 16, 11, 15),
)


def named_examples():
    e = regina.ExampleLink
    k = regina.Link.fromPD(list(ATLAS_817_PD))
    r = regina.Link(k)
    r.reverse()
    return [
        ("unknot", e.unknot()),
        ("right-trefoil", e.trefoilRight()),
        ("left-trefoil", e.trefoilLeft()),
        ("figure-eight", e.figureEight()),
        ("8_17/atlas", k),
        ("8_17/reverse", r),
    ]


def catalogue_match(k, limit=256):
    """Try certified type III moves followed by monotone I/II reductions."""
    goals = {signature(v): label for label, v in named_examples()}
    root = regina.Link(k)
    root.simplifyToLocalMinimum()
    queue = deque([root])
    seen = {signature(root)}
    while queue:
        v = queue.popleft()
        key = signature(v)
        if key in goals:
            return goals[key]
        if len(seen) >= limit:
            continue
        for crossing in v.crossings():
            for side in (0, 1):
                w = v.withR3(crossing, side)
                if w is None:
                    continue
                w.simplifyToLocalMinimum()
                a = signature(w)
                if a not in seen:
                    seen.add(a)
                    queue.append(w)
    return None


def simplified(k):
    v = regina.Link(k)
    v.simplify()
    return v


def equivalent(left, right, *, max_states=2000):
    classical(left)
    classical(right)
    a, b = simplified(left), simplified(right)
    s, t = signature(a), signature(b)
    if s == t:
        return True
    # Distinct known oriented knot types. The two 8_17 entries have the
    # same Jones polynomial; their unequal M11 counts are replayed separately.
    known = {signature(k) for _, k in named_examples()}
    if s in known and t in known:
        return False
    if a.jones() != b.jones():
        return False
    ca, cb = catalogue_match(left), catalogue_match(right)
    if ca is not None and cb is not None:
        return ca == cb
    if not a.size() or not b.size():
        return (b if a.size() == 0 else a).complement().isSolidTorus()
    seen = {s}
    todo = deque([(s, 0)])
    n = a.size() + b.size()
    while todo:
        q, d = todo.popleft()
        if tower_reached(d, n):
            continue
        for v in neighbours(regina.Link.fromSig(q)):
            u = signature(v)
            if u == t:
                return True
            if u in seen:
                continue
            if max_states is not None and len(seen) >= max_states:
                raise Inconclusive("oriented Reidemeister search budget reached")
            seen.add(u)
            todo.append((u, d + 1))
    return False


def pairings(n):
    """All pair-labelled double-occurrence words with first appearances sorted."""

    def visit(word, opens, next_id):
        if len(word) == 2 * n:
            yield word
            return
        if next_id < n:
            yield from visit(word + (next_id,), opens + (next_id,), next_id + 1)
        for j in opens:
            yield from visit(word + (j,), tuple(i for i in opens if i != j), next_id)

    yield from visit((), (), 0)


def candidates(n):
    """Effective enumeration including every oriented n-crossing knot diagram."""
    for word in pairings(n):
        for flags in product(range(4), repeat=n):
            seen = set()
            data = [1, 2 * n]
            for j in word:
                over = bool(flags[j] & 1) != (j in seen)
                data.extend([j, 1 if over else -1])
                seen.add(j)
            for j, f in enumerate(flags):
                data.extend([j, 1 if f & 2 else -1])
            yield data


def knot_name(k, *, max_states=2000, max_candidates=5000):
    """First equivalent code in one fixed effective list, including six disjoint catalogued types."""
    classical(k)
    direct = catalogue_match(k)
    if direct is not None:
        return direct
    k = simplified(k)
    examples = named_examples()
    names = {signature(v): s for s, v in examples}
    key = signature(k)
    if key in names:
        return names[key]
    for label, example in examples:
        if equivalent(k, example, max_states=max_states):
            return label
    return enumerated_name(k, max_states=max_states, max_candidates=max_candidates)


def enumerated_name(k, *, max_states=2000, max_candidates=5000):
    """Canonical Gauss enumeration, also callable independently of the named prefix."""
    classical(k)
    # A local simplification can bound the required enumeration. We never
    # start above zero: that would make the identifier presentation dependent.
    ref = regina.Link(k)
    ref.simplifyToLocalMinimum()
    tested = 0
    for n in range(ref.size() + 1):
        for i, data in enumerate(candidates(n)):
            if max_candidates is not None and tested >= max_candidates:
                raise Inconclusive("canonical knot enumeration budget reached")
            tested += 1
            v = regina.Link.fromJenkins(data)
            if v.isClassical() and equivalent(ref, v, max_states=max_states):
                return f"gauss/{n}/{i}"
    raise AssertionError("the enumeration must contain the input diagram")
