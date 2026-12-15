"""Recover exact squared distances from graph-local readings on integer fixtures.

The inputs are consistent frameworks, with distinct integer xyz triples and
zero-based edges of a connected undirected graph. Coordinates are confined to
the two measurement oracles, the final comparison and separate reflection
and endpoint certificates. The decoder receives integer squared distances, plus relative
orientation signs only in the three-hop experiment. Labels stay fixed. A table
identifies a placement up to translations, rotations and global reflection.

With no arguments the inputs are those of ring_profile_audit.py. The stored
cyclodextrin host triples are scaled fractional coordinates. Treating them as
Euclidean triples here does not reconstruct the physical crystal metric.
"""

import argparse
import json
from collections import deque
from collections.abc import Callable
from dataclasses import asdict, dataclass
from hashlib import sha256
from itertools import combinations, product
from math import comb, gcd, isqrt
from pathlib import Path
from typing import TypeAlias

if __package__:
    from .ring_profile_audit import DEFAULTS, STRUCTURES, Pair, Point, parse
else:
    from ring_profile_audit import DEFAULTS, STRUCTURES, Pair, Point, parse

Triangle: TypeAlias = tuple[int, int, int]
Step: TypeAlias = tuple[int, int, int, int, int]
Read: TypeAlias = Callable[[int, int], int]
Sign: TypeAlias = Callable[[Step], int]
Table: TypeAlias = list[list[int]]
Graph: TypeAlias = list[set[int]]


def order(a: int, b: int) -> Pair:
    return (a, b) if a < b else (b, a)


def minus(a: Point, b: Point) -> Point:
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def dot(a: Point, b: Point) -> int:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def normal(xyz: list[Point], face: Triangle) -> Point:
    o, u, v = face
    a, b, c = minus(xyz[u], xyz[o])
    x, y, z = minus(xyz[v], xyz[o])
    return b * z - c * y, c * x - a * z, a * y - b * x


def relative(xyz: list[Point], step: Step) -> int:
    """Relative side of two endpoints in the same ordered triangle frame."""
    i, o, u, v, j = step
    n = normal(xyz, (o, u, v))
    p = dot(n, minus(xyz[i], xyz[o])) * dot(n, minus(xyz[j], xyz[o]))
    return (p > 0) - (p < 0)


def hops(graph: Graph) -> tuple[Table, Table, list[list[Pair]]]:
    n = len(graph)
    dist = [[-1] * n for _ in graph]
    prev = [[-1] * n for _ in graph]
    layers: list[list[Pair]] = [[] for _ in graph]
    for i in range(n):
        queue = deque([i])
        dist[i][i] = 0
        while queue:
            j = queue.popleft()
            for k in sorted(graph[j]):
                if dist[i][k] < 0:
                    dist[i][k] = dist[i][j] + 1
                    prev[i][k] = j
                    queue.append(k)
        for j in range(i + 1, n):
            if dist[i][j] == -1:
                raise ValueError("disconnected graph")
            layers[dist[i][j]].append((i, j))
    return dist, prev, layers


def path(prev: Table, i: int, j: int) -> list[int]:
    seq = [j]
    while j != i:
        j = prev[i][j]
        seq.append(j)
    return seq[::-1]


def read_pairs(n: int, pairs: set[Pair], read: Read) -> Table:
    d = [[-1] * n for _ in range(n)]
    for i in range(n):
        d[i][i] = 0
    for i, j in pairs:
        d[i][j] = d[j][i] = read(i, j)
    return d


def exact(n: int, d: int) -> int:
    q, r = divmod(n, d)
    if r:
        raise ValueError("nonintegral squared distance in integer fixture")
    if q <= 0:
        raise ValueError("coincident or inconsistent labels")
    return q


def inner(d: Table, o: int, i: int, j: int) -> int:
    """Twice the dot product of displacements based at o."""
    return d[o][i] + d[o][j] - d[i][j]


@dataclass(frozen=True)
class Projection:
    """For a triangle, squared heights scaled by twice the Gram determinant."""

    det: int
    numerator: int
    left: int
    right: int

    def resolve(self, side: int) -> int:
        product = self.left * self.right
        root = isqrt(product)
        if root * root != product or (root and side not in (-1, 1)):
            raise ValueError("invalid integral height product or missing sign")
        return exact(self.numerator - side * root, self.det)


def triangle(d: Table, step: Step) -> Projection | None:
    i, o, u, v, j = step
    a, b, c = 2 * d[o][u], inner(d, o, u, v), 2 * d[o][v]
    det = a * c - b * b
    if det <= 0:
        return None
    x, y = inner(d, o, i, u), inner(d, o, i, v)
    s, t = inner(d, o, j, u), inner(d, o, j, v)
    h = 2 * det * d[o][i] - x * (c * x - b * y) - y * (a * y - b * x)
    k = 2 * det * d[o][j] - s * (c * s - b * t) - t * (a * t - b * s)
    if h < 0 or k < 0:
        raise ValueError("inconsistent squared height")
    num = det * (d[o][i] + d[o][j]) - x * (c * s - b * t) - y * (a * t - b * s)
    return Projection(det, num, h, k)


def tetra(
    d: Table, i: int, j: int, o: int, u: int, v: int, w: int, modulus: int = 0
) -> int | None:
    """Use the adjugate of the doubled Gram matrix to recover a missing pair."""
    a, b, c = 2 * d[o][u], inner(d, o, u, v), inner(d, o, u, w)
    e, f, g = 2 * d[o][v], inner(d, o, v, w), 2 * d[o][w]
    aa, ab, ac = e * g - f * f, c * f - b * g, b * f - c * e
    det = a * aa + b * ab + c * ac
    if (not modulus and det <= 0) or (modulus and gcd(det, modulus) != 1):
        return None
    bb, bc, cc = a * g - c * c, b * c - a * f, a * e - b * b
    x, y, z = inner(d, o, i, u), inner(d, o, i, v), inner(d, o, i, w)
    r, s, t = inner(d, o, j, u), inner(d, o, j, v), inner(d, o, j, w)
    cross = (
        x * (aa * r + ab * s + ac * t)
        + y * (ab * r + bb * s + bc * t)
        + z * (ac * r + bc * s + cc * t)
    )
    num = (d[o][i] + d[o][j]) * det - cross
    if modulus:
        return num * pow(det, -1, modulus) % modulus
    return exact(num, det)


@dataclass
class Ranks:
    flat_tetrahedra: int = 0
    collinear_triangles: int = 0
    planar_recoveries: int = 0
    linear_recoveries: int = 0


Inference: TypeAlias = tuple[int, int, int, int, int, int]


def recover(
    d: Table,
    i: int,
    j: int,
    anchors: list[int],
    ranks: Ranks,
) -> int | None:
    """All listed anchors have known readings to i and j. Try complete subsets."""
    for o, u, v, w in combinations(anchors, 4):
        if min(d[o][u], d[o][v], d[o][w], d[u][v], d[u][w], d[v][w]) < 0:
            continue
        answer = tetra(d, i, j, o, u, v, w)
        if answer is not None:
            return answer
        ranks.flat_tetrahedra += 1
    # A lower-dimensional shared span suffices when it contains either endpoint.
    for o, u, v in combinations(anchors, 3):
        if min(d[o][u], d[o][v], d[u][v]) < 0:
            continue
        p = triangle(d, (i, o, u, v, j))
        if p is None:
            ranks.collinear_triangles += 1
        elif not (p.left and p.right):
            ranks.planar_recoveries += 1
            return p.resolve(0)
    for o, u in combinations(anchors, 2):
        a = 2 * d[o][u]
        if a <= 0:
            continue
        x, y = inner(d, o, i, u), inner(d, o, j, u)
        if x * x == 2 * a * d[o][i] or y * y == 2 * a * d[o][j]:
            ranks.linear_recoveries += 1
            return exact(a * (d[o][i] + d[o][j]) - x * y, a)
    return None


def lift(d: Table, prev: Table, layers: list[list[Pair]], ranks: Ranks) -> None:
    """Induct on hop count. All distances used here have smaller hop count."""
    for pairs in layers[5:]:
        for i, j in pairs:
            result = recover(d, i, j, path(prev, i, j)[1:-1], ranks)
            if result is None:
                raise ValueError(f"no sufficient interior span on chosen path {(i, j)}")
            d[i][j] = d[j][i] = result


@dataclass
class Hinge:
    face: Triangle
    moving: set[int]
    markers: list[Step]


def hinges(graph: Graph, hop: Table) -> tuple[int, list[Hinge]]:
    """Orient degree-two cuts away from a central root and retain active cuts."""
    root = min(range(len(graph)), key=lambda i: (len(graph[i]) == 2, max(hop[i]), i))
    cuts = []
    for c, neighbors in enumerate(graph):
        if len(neighbors) != 2 or c == root:
            continue
        u, v = sorted(neighbors, key=lambda i: (hop[root][i], i))
        if len(graph[u]) == 1 or len(graph[v]) == 1:
            continue
        moving = {v}
        q = [v]
        while q:
            x = q.pop()
            for y in graph[x] - moving - {c}:
                moving.add(y)
                q.append(y)
        if u not in moving:
            steps = [
                (i, u, c, v, j)
                for i in sorted(graph[u] - {c})
                for j in sorted(graph[v] - {c})
            ]
            cuts.append(Hinge((u, c, v), moving - {v}, steps))
    cuts.sort(key=lambda cut: hop[root][cut.face[1]], reverse=True)
    return root, cuts


def schedule(
    hop: Table, prev: Table, pairs: list[Pair], cuts: list[Hinge]
) -> tuple[list[Step], list[Inference]]:
    """Plan by graph alone. Validate the required ranks later on each branch."""
    pending = dict.fromkeys(pairs)
    marks = [step for cut in cuts for step in cut.markers]
    known = [{j for j, x in enumerate(row) if x <= 3} for row in hop]
    markers: list[Step] = []
    log: list[Inference] = []

    def insert(i: int, j: int) -> None:
        del pending[order(i, j)]
        known[i].add(j)
        known[j].add(i)

    while pending:
        before = len(pending)
        for i, j in list(pending):
            for o, u, v, w in combinations(sorted(known[i] & known[j]), 4):
                if {u, v, w} <= known[o] and {v, w} <= known[u] and w in known[v]:
                    log.append((i, j, o, u, v, w))
                    insert(i, j)
                    break
        if len(pending) < before:
            continue
        for step in marks:
            if order(step[0], step[4]) in pending:
                markers.append(step)
                insert(step[0], step[4])
                break
        else:
            i, j = next(iter(pending))
            _, o, u, v, _ = path(prev, i, j)
            markers.append((i, o, u, v, j))
            insert(i, j)
    return markers, log


def anchors_for(i: int, earlier: list[int], hop: Table) -> list[int]:
    """Choose small local triangles, retaining all previous bonds if feasible."""
    if len(earlier) <= 3:
        return earlier
    mandatory = {j for j in earlier[:3] if hop[i][j] == 1}
    local = [j for j in earlier if hop[i][j] <= 4]
    for face in combinations([j for j in local if hop[i][j] <= 3], 3):
        if not mandatory.issubset(face) or any(
            hop[j][k] > 3 for j, k in combinations(face, 2)
        ):
            continue
        for w in local:
            if w not in face and all(hop[w][j] <= 3 for j in face):
                return [*face, w]
    raise ValueError(f"no local sparse frame for {i}")


def sparse(
    hop: Table, read: Read, ranks: Ranks, sign: Sign | None
) -> tuple[Table, set[Pair], int]:
    """Use four readings per new site, or three readings plus one side bit."""
    n = len(hop)
    labels = sorted(range(n), key=lambda j: (hop[0][j], j))
    d = read_pairs(n, set(), read)
    pairs = set()
    bits = 0
    for t, i in enumerate(labels):
        earlier = sorted(labels[:t], key=lambda j: (hop[i][j], j))
        anchors = earlier[:4] if sign is None else anchors_for(i, earlier, hop)
        if any(hop[i][j] > 4 for j in anchors):
            raise AssertionError("nonlocal predecessor")
        for j in anchors[: 4 if sign is None else 3]:
            pairs.add(order(i, j))
            d[i][j] = d[j][i] = read(i, j)
        if sign is not None and len(anchors) == 4:
            o, u, v, j = anchors
            step = i, o, u, v, j
            p = triangle(d, step)
            if p is None:
                raise ValueError("collinear sparse face")
            if p.left and p.right:
                side = sign(step)
                bits += 1
            else:
                side = 0
            d[i][j] = d[j][i] = p.resolve(side)
        for j in earlier:
            if j in anchors:
                continue
            result = recover(d, i, j, anchors, ranks)
            if result is None:
                raise ValueError(f"insufficient sparse anchors for {(i, j)}")
            d[i][j] = d[j][i] = result
    return d, pairs, bits


MOD = 2**61 - 1


def mirror(xyz: list[Point], cut: Hinge) -> Callable[[Point], Point]:
    """Reflection in the original cut plane, over rationals reduced modulo MOD."""
    o = xyz[cut.face[0]]
    n = normal(xyz, cut.face)
    inverse = pow(dot(n, n), -1, MOD)

    def flip(p: Point) -> Point:
        h = 2 * dot(minus(p, o), n) * inverse % MOD
        return (
            (p[0] - h * n[0]) % MOD,
            (p[1] - h * n[1]) % MOD,
            (p[2] - h * n[2]) % MOD,
        )

    return flip


def terminal_supports(n: int, cuts: list[Hinge]) -> list[tuple[int, list[int]]]:
    """Choose disjoint terminal sides, excluding all labels on their pivot plane."""
    terminals: list[tuple[int, list[int]]] = []
    centers = {cut.face[1] for cut in cuts}
    occupied: set[int] = set()
    for cut in cuts:
        u, c, v = cut.face
        fixed = set(range(n)) - cut.moving - set(cut.face)
        for side, neighbor in ((fixed, u), (cut.moving, v)):
            if centers.isdisjoint(side | {neighbor}):
                if not side or not side.isdisjoint(occupied):
                    raise ValueError("terminal supports must be nonempty and disjoint")
                occupied.update(side)
                terminals.append((c, sorted(side)))
    return terminals


def endpoint_certificate(
    xyz: list[Point], hop: Table, cuts: list[Hinge]
) -> dict[str, object]:
    """Tight unrestricted query bound after the G³ table count is certified.

    Every isolating transcript must touch every terminal support. Otherwise
    reflecting that side preserves the entire transcript and toggles its own
    marker. Each query has only two endpoints, including on an adaptive path.
    The upper bound is a separate test of injectivity on *every* flip word.
    Modular disagreement proves distinct exact values, without assumptions
    about floating-point or experimental resolution.
    """
    if not cuts:
        return {"minimum_extra_pairs": 0}
    terminals = terminal_supports(len(xyz), cuts)
    lower = (len(terminals) + 1) // 2
    if len(cuts) > 15 or len(terminals) > 6:
        raise ValueError("endpoint enumeration exceeds audit limit")
    reps = [side[0] for _, side in terminals]
    images = {i: [xyz[i]] for i in reps}
    # Appending the reflected half preserves a common bit index for each
    # label, including when that bit fixes this particular label.
    for cut in cuts:
        flip = mirror(xyz, cut)
        for i, points in images.items():
            points.extend([flip(p) for p in points] if i in cut.moving else points[:])
    words = 2 ** len(cuts)
    values = {}
    for i, j in combinations(reps, 2):
        values[i, j] = [
            dot(v, v) % MOD
            for a, b in zip(images[i], images[j], strict=True)
            for v in [minus(a, b)]
        ]
    for queries in combinations(values, lower):
        columns = [values[q] for q in queries]
        rows = list(zip(*columns, strict=True))
        if len(set(rows)) == words:
            return {
                "terminal_centers_and_supports": terminals,
                "minimum_extra_pairs": lower,
                "pairs": queries,
                "hops": [hop[i][j] for i, j in queries],
                "first_word_squared_readings": [
                    dot(minus(xyz[i], xyz[j]), minus(xyz[i], xyz[j]))
                    for i, j in queries
                ],
                "distinct_residues_per_pair": [len(set(col)) for col in columns],
                "distinct_joint_residues": words,
                "word_ordered_residues_sha256": sha256(
                    json.dumps(rows, separators=(",", ":")).encode()
                ).hexdigest(),
            }
    raise ValueError("no sharp endpoint design certified")


def reflection_certificate(
    xyz: list[Point], cuts: list[Hinge], signs: list[tuple[Step, int]]
) -> int:
    """Certify distinctness for every independent cut flip using modular images.

    A word is applied from the leaves inward. A deeper cut leaves every
    shallower pivot triple in place. Hence each plane in this order is
    still its original plane. Each label needs just its own image set.
    """
    if any(not bit for _, bit in signs):
        raise ValueError("a marker tetrahedron has zero volume")
    required = {cut.face[1] for cut in cuts}
    covered = [step[2] for step, _ in signs if step[2] in required]
    if set(covered) != required or len(covered) != len(required):
        raise ValueError("expected exactly one marker per active cut")
    if not cuts:
        return len(xyz)
    # Each image may split at every cut moving that label. Bound the
    # *total* before materializing any sets, even on long acyclic inputs.
    budget = 500_000
    for i in range(len(xyz)):
        depth = sum(i in cut.moving for cut in cuts)
        if depth >= budget.bit_length():
            raise ValueError("reflection image budget exceeded")
        budget -= 1 << depth
        if budget < 0:
            raise ValueError("reflection image budget exceeded")
    images = [{(x % MOD, y % MOD, z % MOD)} for x, y, z in xyz]
    moved: set[int] = set()
    for cut in cuts:
        if moved.intersection(cut.face):
            raise ValueError("a previous reflection can move this pivot")
        moved.update(cut.moving)
        # A marker lies entirely on one side, allowing its three pivot
        # labels on either side, unless its endpoints straddle its own cut.
        for step, _ in signs:
            inside = set(step) & cut.moving
            outside = set(step) - cut.moving - set(cut.face)
            if step[2] == cut.face[1]:
                if set(step[1:4]) != set(cut.face) or not inside or not outside:
                    raise ValueError("marker does not span its cut")
            elif inside and outside:
                raise ValueError("another marker straddles this cut")
        flip = mirror(xyz, cut)
        for i in cut.moving:
            images[i].update({flip(p) for p in images[i]})
    count = sum(map(len, images))
    if len(set().union(*images)) != count:
        raise ValueError("modular image sets overlap")
    return count


def reject_word(
    base: Table, hop: Table, log: list[Inference], signs: list[tuple[Step, int]]
) -> Pair | None:
    """Seek an exact contradiction modulo MOD, including nonintegral competitors.

    Each candidate branch starts with rational four-hop distances. The first
    reconstruction log depends only on the known inputs and the marker word.
    Every division must invert a unit. A disagreement proves a real competitor
    with this word impossible because all forced entries are rational.
    """
    d = [row.copy() for row in base]
    for step, bit in signs:
        p = triangle(base, step)
        if p is None:
            raise ValueError("singular marker")
        root = isqrt(p.left * p.right)
        if root * root != p.left * p.right:
            raise ValueError("unsupported irrational marker product")
        i, _, _, _, j = step
        d[i][j] = d[j][i] = (p.numerator - bit * root) * pow(p.det, -1, MOD) % MOD
    for i, j, o, u, v, w in log:
        value = tetra(d, i, j, o, u, v, w, MOD)
        if value is None:
            raise ValueError("nonunit in four-hop inference")
        d[i][j] = d[j][i] = value
    if any(d[i][j] < 0 for i, j in combinations(range(len(hop)), 2) if hop[i][j] <= 4):
        raise ValueError("incomplete four-hop inference")
    labels = sorted(range(len(hop)), key=lambda i: (hop[0][i], i))
    for index, i in enumerate(labels[4:], 4):
        earlier = sorted(labels[:index], key=lambda j: (hop[i][j], j))
        o, u, v, w = earlier[:4]
        for j in earlier[4:]:
            value = tetra(d, i, j, o, u, v, w, MOD)
            if value is None:
                raise ValueError("nonunit in sparse replay")
            if d[i][j] >= 0 and value != d[i][j] % MOD:
                return (i, j)
            d[i][j] = d[j][i] = value
    return None


def close_cycles(
    base: Table,
    hop: Table,
    log: list[Inference],
    markers: list[Step],
    cuts: list[Hinge],
    sign: Sign,
) -> tuple[list[tuple[Step, int]], dict[str, object]]:
    """Read only cut bits. Infer all other signs when just one word survives."""
    centers = {cut.face[1] for cut in cuts}
    fixed = [(s, sign(s)) for s in markers if s[2] in centers]
    free = [s for s in markers if s[2] not in centers]
    if not free:
        return fixed, {"words": 1, "rejected": 0}
    if len(free) > 12:
        raise ValueError("too many noncut signs for exhaustive certificate")
    failures = []
    survivor = None
    for bits in product((-1, 1), repeat=len(free)):
        trial = fixed + list(zip(free, bits, strict=True))
        conflict = reject_word(base, hop, log, trial)
        if conflict is None:
            if survivor is not None:
                raise ValueError("more than one noncut candidate survives")
            survivor = trial
        else:
            failures.append((bits, conflict))
    if survivor is None:
        raise AssertionError("no surviving marker word on consistent data")
    return survivor, {
        "words": 2 ** len(free),
        "rejected": len(failures),
        "first_conflicts": failures,
    }


def complete_four(
    base: Table, signs: list[tuple[Step, int]], log: list[Inference], ranks: Ranks
) -> Table:
    """Validate every marker, support and division again over the integers."""
    d = [row.copy() for row in base]
    for step, bit in signs:
        i, o, u, v, j = step
        p = triangle(base, step)
        if p is None:
            raise ValueError("collinear marker triangle")
        d[i][j] = d[j][i] = p.resolve(bit)
    for i, j, o, u, v, w in log:
        result = recover(d, i, j, [o, u, v, w], ranks)
        if result is None:
            raise ValueError("insufficient common span in four-hop reconstruction")
        d[i][j] = d[j][i] = result
    return d


def verify(d: Table, read: Read) -> int:
    for i, j in combinations(range(len(d)), 2):
        if d[i][j] != d[j][i] or d[i][j] != read(i, j):
            raise AssertionError(f"failed pair {(i, j)}")
    return comb(len(d), 2)


def audit(source: Path) -> dict[str, object]:
    raw = source.read_bytes()
    xyz, bonds = parse(raw)
    n = len(xyz)
    graph: Graph = [set() for _ in xyz]
    for i, j in bonds:
        graph[i].add(j)
        graph[j].add(i)
    hop, prev, layers = hops(graph)
    root, cuts = hinges(graph, hop)
    count_by_hop = [len(e) for e in layers[1:] if e]
    near = {pair for layer in layers[:4] for pair in layer}
    fourth = layers[4] if n > 4 else []

    def read(i: int, j: int) -> int:
        v = minus(xyz[i], xyz[j])
        return dot(v, v)

    def sign(step: Step) -> int:
        return relative(xyz, step)

    report: dict[str, object] = {
        "file": source.name,
        "sha256": sha256(raw).hexdigest(),
        "labels": n,
        "bonds": len(bonds),
        "diameter": len(count_by_hop),
        "pairs_by_hop_from_one": count_by_hop,
    }
    total = 0
    table = read_pairs(n, near.union(fourth), read)
    ranks = Ranks()
    lift(table, prev, layers, ranks)
    checks = verify(table, read)
    total += checks
    report["four_hop"] = {
        "pairs_read": len(near) + len(fourth),
        "verified": checks,
        "rank_events": asdict(ranks),
    }

    base = read_pairs(n, near, read)
    ranks = Ranks()
    markers, log = schedule(hop, prev, fourth, cuts)
    read_bits = []

    def query(step: Step) -> int:
        read_bits.append(step)
        return sign(step)

    try:
        signs, cyclic = close_cycles(base, hop, log, markers, cuts, query)
        d = complete_four(base, signs, log, ranks)
        lift(d, prev, layers, ranks)
        checks = verify(d, read)
        total += checks
        report["three_hop"] = {
            "pairs_read": len(near),
            "verified": checks,
            "forced_by_common_frames": len(log),
            "side_bits_read": len(read_bits),
            "side_bits_inferred": len(signs) - len(read_bits),
            "markers": signs,
            "rank_events": asdict(ranks),
        }
        # Independent injection test for all simultaneous cut reflections.
        residues = reflection_certificate(xyz, cuts, signs)
        report["three_hop_certificate"] = {
            "tables": 2 ** len(cuts),
            "modulus": MOD,
            "root": root,
            "independent_bits": len(cuts),
            "cut_faces": [cut.face for cut in cuts],
            "distinct_label_images_modulo": residues,
            "noncut_word_check": cyclic,
        }
    except ValueError as exc:
        report.setdefault(
            "three_hop", {"inconclusive": str(exc), "rank_events": asdict(ranks)}
        )
        report["three_hop_certificate"] = {"inconclusive": str(exc)}

    else:
        try:
            report["unrestricted_after_three_hops"] = endpoint_certificate(
                xyz, hop, cuts
            )
        except ValueError as exc:
            report["unrestricted_after_three_hops"] = {"inconclusive": str(exc)}

    for name, oracle in (("sparse_four", None), ("sparse_three", sign)):
        ranks = Ranks()
        try:
            d, pairs, bits = sparse(hop, read, ranks, oracle)
        except ValueError as exc:
            report[name] = {"inconclusive": str(exc), "rank_events": asdict(ranks)}
            continue
        checks = verify(d, read)
        total += checks
        report[name] = {
            "pairs_read": len(pairs),
            "side_bits_used": bits,
            "max_hop": max(hop[i][j] for i, j in pairs),
            "bonds_retained": len(pairs.intersection(bonds)),
            "verified": checks,
            "rank_events": asdict(ranks),
        }
    report["verified_pairs_including_repeats"] = total
    return report


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "files", nargs="*", type=Path, help="connected integer framework JSON"
    )
    args = parser.parse_args()
    files = args.files or [STRUCTURES / f"{name}-input.json" for name in DEFAULTS]
    try:
        results = [audit(f) for f in files]
    except (TypeError, ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
