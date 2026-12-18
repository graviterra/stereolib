"""Exact finite checks for 'How many phases can a benzenoid hide?'.

Python 3.10+, standard library only. No Lean build or external datasets.
Theorems for arbitrary graphs, vectors and ranks are proved in the manuscript.
"""

from collections import Counter, deque
from itertools import combinations, product
from math import comb


P = (0, 1, 2, 4, 6, 7, 3, 9, 5, 10, 12, 8, 14, 16, 11, 17, 13, 19, 15,
     20, 22, 18, 23, 24, 21)
Q = (1, 2, 3, 0, 5, 6, 8, 4, 10, 11, 7, 13, 9, 15, 16, 12, 18, 14, 20,
     21, 17, 22, 19, 23, 24)
R = (1, 2, 3, 0, 5, 6, 8, 4, 9, 11, 7, 13, 15, 10, 17, 12, 18, 14, 20,
     16, 21, 22, 19, 23, 24)
# The six corners in cyclic order, with Euclidean position (x/2, sqrt(3)y/2).
OFFSETS = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


def disk(radius):
    return {(i, j) for i in range(-radius, radius+1)
            for j in range(-radius, radius+1) if abs(i+j) <= radius}


def corners(cell):
    i, j = cell
    return [(3*i+x, i+2*j+y) for x, y in OFFSETS]


def graph(cells):
    faces = [corners(c) for c in sorted(cells)]
    vertices = sorted(set().union(*faces))
    left = [u for u in vertices if u[0] % 3 == 2]
    right = [u for u in vertices if u[0] % 3 == 1]
    assert len(left) == len(right) == len(vertices) // 2
    adj = [set() for _ in right]
    for f in faces:
        for u, v in zip(f, f[1:] + f[:1]):
            if u in left:
                u, v = v, u
            adj[right.index(u)].add(left.index(v))
    # Edge-connected gluing of cycles is 2-connected. Euler excludes holes.
    reached = {0}
    while True:
        new = reached | {i for i, f in enumerate(faces)
                         if any(len(set(f) & set(faces[j])) == 2 for j in reached)}
        if new == reached:
            break
        reached = new
    assert len(reached) == len(faces) == sum(map(len, adj)) - len(vertices) + 1
    return left, right, adj, faces


def matchings(adj):
    """Branch on a least-degree remaining right vertex."""
    order = range(len(adj))
    current = [-1] * len(adj)

    def extend(pending, used):
        if not pending:
            yield tuple(current)
            return
        i = min(pending, key=lambda j: len(adj[j] - used))
        for v in sorted(adj[i] - used):
            current[i] = v
            yield from extend(pending - {i}, used | {v})

    return sorted(extend(set(order), set()))


def nontrivial_cycles(p, q):
    perm = dict(zip(p, q))
    blocks = set()
    while perm:
        i = next(iter(perm))
        block = set()
        while i in perm:
            block.add(i)
            i = perm.pop(i)
        if len(block) > 1:
            blocks.add(frozenset(block))
    return frozenset(blocks)


def stripe_checks(left, right, adj, drawings):
    """Count compatible permutations by ruling out any alternating cycle."""
    def unique(p, bits):
        # An alternative permutation uses a monochromatic directed cycle.
        successors = [set() for _ in p]
        for i, v in enumerate(p):
            successors[v] = {w for w in adj[i] if w != v and bits[v] == bits[w]}
        counts = [0]*len(p)
        for out in successors:
            for w in out:
                counts[w] += 1
        todo = deque(v for v, n in enumerate(counts) if n == 0)
        while todo:
            for w in successors[todo.popleft()]:
                counts[w] -= 1
                if not counts[w]:
                    todo.append(w)
        return not any(counts)

    # Stripe coordinate increases by one from base to apex. For the three
    # directions use the actual embedding, without assumptions on the boundary.
    steps = ((-2, 0), (1, 1), (1, -1))
    stripes = {}
    for dx, dy in steps:
        score = [dx*x + 3*dy*y for x, y in left]
        assert all((t-score[0]) % 6 == 0 for t in score)
        stripes[dx, dy] = [((t-score[0])//6) % 2 for t in score]
    for p in drawings:
        assert all(unique(p, bits) for bits in stripes.values())
        for i, v in enumerate(p):
            bits = stripes[left[v][0]-right[i][0], left[v][1]-right[i][1]].copy()
            bits[v] ^= 1
            assert unique(p, bits)
    return (len(left)+3)*len(drawings)


def check_pair_rows(drawings, adj, neighbors):
    """Construct each flip outcome by peeling, then test it on every drawing."""
    reverse = [{i for i, row in enumerate(adj) if j in row} for j in range(len(adj))]
    for a, p in enumerate(drawings):
        for b in neighbors[a]:
            if b <= a:
                continue
            q = drawings[b]
            outside = {i for i, v in enumerate(p) if v == q[i]}
            right = set(range(len(p)))
            left = right.copy()
            trail = []
            while outside:
                for i in outside:
                    v = p[i]
                    if len(adj[i] & left) <= 2:
                        options = [(0, j) for j in adj[i] & left - {v}]
                        break
                    if len(reverse[v] & right) <= 2:
                        options = [(1, j) for j in reverse[v] & right - {i}]
                        break
                else:
                    raise AssertionError("no removable pair")
                trail.append((i, v, options))
                left.remove(v)
                right.remove(i)
                outside.remove(i)
            assert len(left) == len(right) == 3
            z, w = [0]*len(p), [0]*len(p)
            for i, v, options in reversed(trail):
                z[v] = w[i] = 1 - sum((z, w)[side][j] for side, j in options)
            compatible = [j for j, d in enumerate(drawings)
                          if all(w[t] == z[u] for t, u in enumerate(d))]
            assert compatible == [a, b]


def check_source(adj):
    """Cross-check the plane patch against the earlier benzo[a]coronene labelling."""
    smiles = "c12c3c4c5c6c1c7c8ccccc8c2ccc3ccc4ccc5ccc6cc7"
    left = [8, 4, 5, 9, 12, 13, 11, 10, 7, 3, 0, 1, 2, 6]
    right = [6, 3, 7, 11, 13, 12, 10, 9, 5, 2, 0, 1, 4, 8]
    assert sorted(left) == sorted(right) == list(range(14))
    atom, pending, edges = -1, {}, []
    for c in smiles:
        if c == "c":
            atom += 1
            if atom:
                edges.append((atom-1, atom))
        elif c in pending:
            edges.append((pending.pop(c), atom))
        else:
            pending[c] = atom
    assert not pending and atom == 27 and len(edges) == 35
    mapped = [set() for _ in adj]
    for u, v in edges:
        odd, even = (u, v) if u % 2 else (v, u)
        assert odd % 2 and not even % 2
        mapped[right[odd//2]].add(left[even//2])
    assert mapped == adj


def inspect(cells, expected):
    left, right, adj, faces = graph(cells)
    if len(left) == 14:
        check_source(adj)
    drawings = matchings(adj)
    assert all({p[i] for p in drawings} == row for i, row in enumerate(adj))
    isolates = stripe_checks(left, right, adj, drawings)
    by_face = [(set(left.index(u) for u in f if u in left),
                set(right.index(u) for u in f if u in right)) for f in faces]
    index = {p: i for i, p in enumerate(drawings)}
    neighbors = [set() for _ in drawings]
    maximum = 0
    for i, p in enumerate(drawings):
        active = []
        for l, r in by_face:
            if {p[j] for j in r} != l:
                continue
            q = list(p)
            for j in r:
                q[j], = (adj[j] & l) - {p[j]}
            neighbors[i].add(index[tuple(q)])
            active.append(l)
        # Two alternating hexagons share a site iff they share a matched edge.
        possible = {frozenset()}
        for sites in active:
            possible |= {s | sites for s in possible if not s & sites}
        maximum = max(maximum, max(map(len, possible)) // 3)
    reached, stack = {0}, [0]
    while stack:
        for j in neighbors[stack.pop()] - reached:
            reached.add(j)
            stack.append(j)
    assert len(reached) == len(drawings)
    check_pair_rows(drawings, adj, neighbors)
    result = (2*len(left), sum(map(len, adj)), len(drawings), maximum)
    assert result == expected
    print(f"V,E,matchings,Clar = {result}, {isolates} isolating patterns checked,"
          f" {sum(map(len, neighbors))//2} flip edges")
    return drawings


def check_circle(drawings):
    assert {P, Q, R} <= set(drawings)
    for q in (Q, R):
        assert nontrivial_cycles(P, q) == {frozenset(range(25))}
    assert sorted(map(len, nontrivial_cycles(Q, R))) == [3, 3]
    # On an outcome with only the ends of this Q-edge marked in stored bits,
    # the only compatible member of the three is Q. Marking neither gives all.
    i = 8
    assert Q[i] == 10 and P[i] != Q[i] != R[i]
    # Independent exhaustive search for repeated cycle partitions at fixed p.
    collisions = []
    for p in drawings:
        seen = {}
        for q in drawings:
            key = nontrivial_cycles(p, q)
            if key in seen:
                collisions.append((p, {q, seen[key]}))
            else:
                seen[key] = q
    assert (P, {Q, R}) in collisions
    print(f"Circle verified, {len(collisions)} repeated partitions beyond first occurrences")


def check_benzo(drawings):
    # Independent re-enumeration on the plane patch, without a SMILES parser.
    columns = {tuple(tuple(sorted(e)) for e in zip(p, q))
               for i, p in enumerate(drawings) for q in drawings[i:]}
    assert len(columns) == 398
    rows = set()
    for bits in product((0, 1), repeat=13):
        z = bits + (0,)
        groups = {}
        for p in drawings:
            groups.setdefault(tuple(z[j] for j in p), []).append(p)
        for w in groups:
            rows.add(frozenset(groups[w]))
    visible = [{tuple(tuple(sorted(e)) for e in zip(p, q)) for p in row for q in row}
               for row in rows]
    sizes = []
    while columns:
        pivots = {next(iter(s)) for row in visible if len(s := columns & row) == 1}
        assert pivots
        sizes.append(len(pivots))
        columns -= pivots
    assert len(rows) == 473 and sizes == [34, 82, 108, 90, 54, 24, 6]
    print(f"Benzo double-dimer pivots {sizes}")


def exchange(word, i, j):
    if (word >> i ^ word >> j) & 1:
        return word ^ (1 << i | 1 << j)
    return word


def det_mod(matrix, prime):
    a = [row[:] for row in matrix]
    det = 1
    for i, row in enumerate(a):
        j = next(k for k in range(i, len(a)) if a[k][i] % prime)
        if i != j:
            a[i], a[j] = a[j], row
            det = -det
        det = det * a[i][i] % prime
        inv = pow(a[i][i], -1, prime)
        for k in range(i+1, len(a)):
            t = a[k][i]*inv % prime
            a[k] = [(x-t*y) % prime for x, y in zip(a[k], a[i])]
    return det


def check_hexagon():
    # Computational words use physical spins, first site least significant.
    words = range(64)
    def alternating(w, step):
        if any((w >> i ^ w >> ((i+step) % 6)) & 1 == 0 for i in (0, 2, 4)):
            return 0
        return (-1)**((w & 21).bit_count())

    a, b = ([alternating(w, step) for w in words] for step in (1, -1))
    def dot(u, v):
        return sum(x*y for x, y in zip(u, v))

    assert (dot(a, a), dot(a, b), dot(b, b)) == (8, 2, 8)
    parent = [[0]*64 for _ in words]
    for w in words:
        for i in range(6):
            parent[w][exchange(w, i, (i+1) % 6)] += 2
            parent[w][exchange(w, i, (i+2) % 6)] += 1
    assert all(dot(row, a) == dot(row, b) == 0 for row in parent)
    sub = [i for i in words if i not in {42, 52}]
    det = det_mod([[parent[i][j] for j in sub] for i in sub], 11)
    assert det == 3
    # Matrices in the nonorthogonal spanning pair, before dividing by eight.
    def form(i, j):
        return [[sum(x[w]*y[exchange(w, i, j)] for w in words)
                 for y in (a, b)] for x in (a, b)]
    assert form(0, 1) == [[-8, -2], [-2, 4]]
    assert form(1, 2) == [[4, -2], [-2, -8]]
    # X_0 Y_1 Z_2 applied to w flips bits 0,1 and contributes i*(-1)^(w1+w2).
    xyz = sum(a[w ^ 3]*b[w]*(-1)**((w >> 1 ^ w >> 2) & 1) for w in words)
    assert xyz == 2
    print(f"Six-site parent minor = {det} mod 11, <A|XYZ|B> = i/4")


def check_lower_bounds():
    # Lower-bound matrix on k logical qubits. Remove a global power of i
    # for integer arithmetic. Every surviving Pauli trace has the stated cost.
    for k in range(1, 6):
        for m in range(1, k+1):
            support = []
            for word in range(1 << k):
                tail = word >> (m-1)
                if tail in (0, (1 << (k-m+1))-1):
                    sign = (-1)**((word & ((1 << (m-1))-1)).bit_count() + bool(tail))
                    support.append((word, sign))
            assert len(support) == 2**m
            # Every entry joins bitwise complements. Only X/Y strings contribute.
            weights = Counter()
            for ys in range(1 << k):
                if sum(s*(-1)**((w & ys).bit_count()) for w, s in support):
                    weights[ys.bit_count()] += 1
            assert min(weights) == m
            assert weights == {m-1+j: comb(k-m+1, j) for j in range(1, k-m+2, 2)}
    print("All 15 rank witnesses for k = 1,...,5 passed")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_hexagon()
    check_lower_bounds()
    check_benzo(inspect(disk(1) | {(2, 0)}, (28, 35, 34, 4)))
    check_circle(inspect(disk(2) - {(0, -2), (2, 0)}, (50, 66, 680, 7)))


if __name__ == "__main__":
    main()
