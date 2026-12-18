"""Compare the 32+32 sign decoder with eight-spin traces. Requires SymPy.

For every site permutation compare graph component selections with fixed
spin strings at each weight. For one representative per cycle type compute
actual Smith factors and recover all marked bits from integer coordinates.

The graph follows One binary decoder, every rank gap, pp. 2–4, with r=5.
Twelve right endpoints can move. The last four stay fixed here.
No external data, previous calculations or project modules are imported.
"""

from functools import reduce
from itertools import permutations
from math import factorial
from operator import xor

from sympy import ZZ, Matrix
from sympy.matrices.normalforms import smith_normal_form


def require(test, detail):
    if not test:
        raise ValueError(detail)


def decoder():
    """Return 49 fixed edges and 12 marks, with zero as the first mark."""
    blocks = [((3,), (1, 2)), ((1, 2), (3,)), ((4, 8, 12), (4, 8, 12))]
    for a, b, c, d, e in (
        (5, 6, 7, 9, 13),
        (10, 16, 17, 18, 25),
        (11, 19, 20, 22, 26),
        (14, 21, 24, 28, 31),
        (15, 23, 27, 29, 30),
    ):
        blocks.extend([((a, b), (c, d, e)), ((c, d, e), (a, b))])
    marks = [(0, 0)]
    edges = []
    labels = [0] * 64
    for i, (left, right) in enumerate(blocks):
        # A double star with tree labels fixed by the leaves.
        tree = [(x, right[0], x) for x in left[1:]]
        tree += [(left[0], y, y) for y in right[1:]]
        tree.append((left[0], right[0], reduce(xor, left[1:], right[0])))
        for x, y, label in tree:
            edges.append((x, y))
            labels[x] ^= label
            labels[32 + y] ^= label
        if i >= 2:  # The first two blocks are reserved.
            marks.append((left[1], right[1]))
    require(labels == list(range(32)) * 2, "decoder syndromes")
    require(len(edges) == 49 and len(marks) == 12, "edge count")
    return edges, marks


def selection_counts(edges):
    """Select components, tracking both part parities and physical weight."""
    neighbors = [[] for _ in range(64)]
    for x, y in edges:
        neighbors[x].append(32 + y)
        neighbors[32 + y].append(x)
    physical = {x for x, _ in edges[:8]}
    seen = set()
    dp = [[0] * 9 for _ in range(4)]
    dp[0][0] = 1
    for v in range(64):
        if v in seen:
            continue
        require(neighbors[v], ("isolated vertex", v))
        stack = [v]
        seen.add(v)
        parity = weight = 0
        while stack:
            x = stack.pop()
            parity ^= 1 if x < 32 else 2
            weight += x in physical
            for y in neighbors[x]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        # Skip or take the entire component, including unmarked components.
        updated = [row.copy() for row in dp]
        for mask, row in enumerate(dp):
            dest = updated[mask ^ parity]
            for k in range(9 - weight):
                dest[k + weight] += row[k]
        dp = updated
    return dp[0]


def fixed_strings(p):
    """Explicit action on the 256 subsets, without using cycle lengths."""
    images = [0]
    for j in p:
        images += [y | (1 << j) for y in images]
    return [x for x, y in enumerate(images) if x == y]


def cycle_type(p):
    seen = set()
    lengths = []
    for x in range(8):
        if x in seen:
            continue
        start = len(seen)
        while x not in seen:
            seen.add(x)
            x = p[x]
        lengths.append(len(seen) - start)
    return tuple(sorted(lengths))


def generators(edges):
    """Pinned sign row and half-differences. Reversal supplies the first row."""
    rows = []
    for side, v in enumerate((1, -1)):
        for vertex in range(32):
            row = [1, v]
            for edge in edges:
                sign = -1 if edge[side] == vertex else 1
                row.extend((sign, v * sign))
            rows.append(row)
    return [rows[0]] + [
        [(x - y) // 2 for x, y in zip(row, rows[0], strict=True)] for row in rows[1:]
    ]


def binary_relations(rows):
    """Track row combinations in elimination over F₂, yielding a kernel basis."""
    pivots = {}
    for i, row in enumerate(rows):
        bits = sum((v % 2) << j for j, v in enumerate(row))
        coeffs = 1 << i
        while bits:
            j = bits.bit_length() - 1
            if j not in pivots:
                pivots[j] = bits, coeffs
                break
            b, c = pivots[j]
            bits ^= b
            coeffs ^= c
        else:
            yield [k for k in range(len(rows)) if coeffs & (1 << k)]


def smith_check(edges, fixed):
    """Read the first twelve pairs of sign coordinates as class labels.

    A binary row relation gives a saturated integer point by halving the
    indicated row sum. For an integer point each marked bit is u+v+p+q
    modulo two on that edge. This functional kills every generator, so
    distinct labels distinguish classes. Smith factors certify exhaustion.
    """
    rows = generators(edges)
    diagonal = smith_normal_form(Matrix(rows), domain=ZZ).diagonal()
    factors = [abs(int(x)) for x in diagonal]
    require(len(factors) == 64 and set(factors) <= {1, 2}, factors)
    order = 1 << factors.count(2)
    require(order == 16 * len(fixed), ("Smith index", factors))
    expected = {x | (pad << 8) for x in fixed for pad in range(16)}
    pairs = range(2, 26, 2)
    for row in rows:
        require(
            all((row[0] + row[1] + row[j] + row[j + 1]) % 2 == 0 for j in pairs),
            "label on generator",
        )
    labels = {0}
    for relation in binary_relations(rows):
        total = [sum(col) for col in zip(*(rows[i] for i in relation), strict=True)]
        require(all(x % 2 == 0 for x in total), "nonintegral representative")
        z = [x // 2 for x in total]
        bits = sum(
            ((z[0] + z[1] + z[j] + z[j + 1]) % 2) << i for i, j in enumerate(pairs)
        )
        labels |= {mask ^ bits for mask in labels}
    require(labels == expected and len(labels) == order, "marked lattice classes")
    return order


def main():
    trees, marks = decoder()
    types = set()
    classes = total = 0
    for p in permutations(range(8)):
        perm = p + (8, 9, 10, 11)
        edges = [(marks[i][0], marks[j][1]) for i, j in enumerate(perm)] + trees
        require(len(set(edges)) == 61, ("repeated edge", p))
        observed = selection_counts(edges)
        fixed = fixed_strings(p)
        expected = [0] * 9
        for x in fixed:
            expected[x.bit_count()] += 16
        shape = cycle_type(p)
        require(observed == expected, (p, observed, expected))
        require(sum(observed) == 16 * (1 << len(shape)), ("total", p))
        if shape not in types:
            classes += smith_check(edges, fixed)
            types.add(shape)
        total += 1
    require(total == factorial(8) and len(types) == 22, (total, types))
    print(f"{total} permutations. Component selections match 16 times the fixed")
    print("spin strings at all nine weights and in total.")
    print(f"{len(types)} Smith forms, one per cycle type. All {classes} lattice")
    print("classes match the fixed strings with four independent padding bits.")


if __name__ == "__main__":
    main()
