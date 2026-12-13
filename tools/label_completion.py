"""Complete dense binary generator labels by independent temporary labels.

All k-bit labels are integers. Include zero once in every label set.
The construction uses a sum-free lift and the full period of a maximal
extension. The output is checked using binary ranks independently of that
construction.
"""

from itertools import chain, combinations

from affine_ring_closure import null_basis
from contact_codes import basis, span, transpose


def indices(mask):
    if type(mask) is not int or mask < 0:
        raise ValueError("expected a nonnegative mask")
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _dependencies(labels, max_weight):
    """Stream a spanning family in order of weight, with a virtual zero."""
    rep = {0: 0}
    for i, label in enumerate(labels):
        if label in rep:
            yield (1 << i) | rep[label]
        else:
            rep[label] = 1 << i
    points = sorted(set(rep) - {0})
    for x, y in combinations(points, 2):
        z = x ^ y
        if y < z and z in rep:
            yield rep[x] | rep[y] | rep[z]
    if max_weight == 3:
        return

    # Present pair sums already give triangles. At each absent sum
    # differences from one fixed pair span all pair differences.
    first = {}
    for x, y in combinations(points, 2):
        z = x ^ y
        if z in rep:
            continue
        pair = rep[x] | rep[y]
        if z in first:
            yield pair | first[z]
        else:
            first[z] = pair


def short_basis(labels, max_weight=4, *, prefix=()):
    """Independent checks spanning all relations through weight 3 or 4."""
    labels = tuple(labels)
    if max_weight not in (3, 4):
        raise ValueError("use weight 3 or 4")
    if any(type(h) is not int or h < 0 for h in labels):
        raise ValueError("expected nonnegative integer labels")
    prefix = tuple(prefix)
    for row in prefix:
        if (
            type(row) is not int
            or not 0 < row < 1 << len(labels)
            or row.bit_count() > max_weight
        ):
            raise ValueError("invalid initial check")
        value = 0
        for j in indices(row):
            value ^= labels[j]
        if value:
            raise ValueError("initial row is not a check")
    target = len(labels) - len(basis(labels))
    chosen = []
    pivots = {}
    if target:
        for row in chain(prefix, _dependencies(labels, max_weight)):
            value = row
            while value:
                j = value.bit_length() - 1
                if j not in pivots:
                    pivots[j] = value
                    chosen.append(row)
                    break
                value ^= pivots[j]
            if len(chosen) == target:
                break
    return tuple(chosen)


def _reduce(x, rows):
    for row in rows:
        if (x >> (row.bit_length() - 1)) & 1:
            x ^= row
    return x


def _obstruction(points, k):
    """Return a triple-preserving nonlinear bit vector, or None."""
    labels = sorted(points - {0})
    triples = short_basis(labels, 3)
    if len(triples) == len(labels) - k:
        return None
    linear = basis(transpose(labels, k))
    value = next(f for f in null_basis(triples, len(labels)) if _reduce(f, linear))
    return {1} | {(x << 1) | (1 ^ ((value >> j) & 1)) for j, x in enumerate(labels)}


def _period(graph, k):
    """Maximal sum-free extension, then projection of its period subgroup."""
    sums = {a ^ b for a in graph for b in graph}
    for z in range(1, 2 << k):
        if z not in sums and z not in graph:
            sums.update(a ^ z for a in graph)
            graph.add(z)
    # The graph contains the vertical unit, so every period is in 1+graph.
    return {(1 ^ z) >> 1 for z in graph if all((1 ^ z ^ a) in graph for a in graph)}


def _quotient(points, k, period):
    """Quotient by the span of the occupied zero fibre."""
    kernel = basis(period & points)
    if not kernel:
        raise ArithmeticError("expected a positive-dimensional zero fibre")
    pivots = {row.bit_length() - 1 for row in kernel}
    free = [i for i in range(k) if i not in pivots]

    def project(x):
        v = _reduce(x, kernel)
        return sum(((v >> i) & 1) << j for j, i in enumerate(free))

    image = {project(x) for x in points}
    if len(free) < 3 or len(image) != (1 << (len(free) - 1)) + 1:
        raise ArithmeticError("unexpected quotient size")
    return image, project, free, span(kernel)


def _section(points, image, project, free, block, forbidden):
    # At stage j only exclusions projecting to a label with top bit j
    # can newly be hit. Each forbids one image of that basis vector.
    bad = [[] for _ in free]
    for x in range(len(block) << len(free)):
        q = project(x)
        if q and ((q in image and x not in points) or x in forbidden):
            bad[q.bit_length() - 1].append((x, q))
    section = [0]
    for j, i in enumerate(free):
        excluded = {x ^ section[q ^ (1 << j)] for x, q in bad[j]}
        u = next((v ^ (1 << i) for v in block if (v ^ (1 << i)) not in excluded), None)
        if u is None:
            raise ArithmeticError("no admissible section")
        section.extend([v ^ u for v in section])
    return section


def _insert(points, k, avoid=0, first=None):
    """Above half, avoid one prescribed point in the span of the insertions.

    At exact half, 'points' already includes the first insertion. It is
    counted in the result. The second one must also be a real pair sum.
    """
    added = [] if first is None else [first]
    graph = _obstruction(points, k)
    if graph is None:
        return added
    if len(points) == (1 << (k - 1)) + 1:
        if first is None:
            seed = next(x for x in range(1 << k) if x not in points and x != avoid)
        else:
            orig = points - {first}
            seed = min({x ^ y for x in orig for y in orig} - points)
        points = points | {seed}
        added.append(seed)
        graph = _obstruction(points, k)
        if graph is None:
            return added
    image, project, free, block = _quotient(points, k, _period(graph, k))
    d = len(free)
    if first is not None and len(block) == 2:
        # Exactly two insertions, with all occupied cosets full. Puncture
        # a nonzero coset, preserving its image and connectivity.
        drop = next(x for x in reversed(added) if project(x))
        added.remove(drop)
        points = points - {drop}
    # Avoid one projected direction. Of the at most two original
    # directions to protect, at most one nonzero combination then
    # poses any further restriction on the section.
    protect = span(basis([avoid, *added]))
    direction = next((project(x) for x in protect if project(x)), 1)
    lower = _insert(image, d, direction)
    if not lower:
        lower = [next(x for x in range(1 << d) if x not in image and x != direction)]
    subspace = set(span(lower)) - {0}
    forbidden = {x for x in protect if project(x) in subspace}
    section = _section(points, image, project, free, block, forbidden)
    return added + [section[x] for x in lower]


def complete(points, k):
    """Certify a triple completion for a spanning set of density at least half."""
    if type(k) is not int or k < 1:
        raise ValueError("expected positive dimension")
    points = set(points)
    if 0 not in points or any(
        type(x) is not int or not 0 <= x < 1 << k for x in points
    ):
        raise ValueError("expected k-bit labels including zero")
    excess = len(points) - (1 << (k - 1))
    if excess < 0 or len(basis(points)) != k:
        raise ValueError("expected spanning labels at density at least half")
    if not excess and _obstruction(points, k) is None:
        return []
    if excess:
        added = _insert(points, k)
    else:
        first = min({x ^ y for x in points for y in points} - points)
        added = _insert(points | {first}, k, first=first)
    m = k - (max(1, excess) - 1).bit_length()
    full = sorted((points | set(added)) - {0})
    if (
        len(added) > max(0, m - 2)
        or not points.isdisjoint(added)
        or len(basis(added)) != len(added)
        or len(short_basis(full, 3)) != len(full) - k
    ):
        raise ArithmeticError("failed independent completion certificate")
    return added
