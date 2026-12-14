"""Replay the plane constraints, augmentation quotient and eight-arm counts.

Run directly with Python 3.10 or newer. Only standard library modules are used.
Binary vectors are integers. Bit i of a group-algebra vector is the coefficient
of the squarefree monomial indexed by subset i, including bit 0 for the unit.
"""

import json
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, pairwise, product
from math import comb, isqrt
from random import Random


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def echelon(rows):
    pivots = {}
    for value in rows:
        while value:
            i = value.bit_length() - 1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return pivots


def orthogonal(rows, width):
    pivots = echelon(rows)
    for i in range(width):
        if i not in pivots:
            vector = 1 << i
            for j in sorted(pivots):
                vector |= ((vector & pivots[j]).bit_count() % 2) << j
            yield vector


def kernel(columns, domain):
    """Relations on the given column indices, by tracking column reduction."""
    pivots = {}
    for index in domain:
        column, source = columns[index], 1 << index
        while column:
            i = column.bit_length() - 1
            if i not in pivots:
                pivots[i] = column, source
                break
            value, relation = pivots[i]
            column ^= value
            source ^= relation
        else:
            yield source


def evaluate(columns):
    """Subset summation from squarefree coefficients to a truth table."""
    table = columns[:]
    for i in range((len(columns) - 1).bit_length()):
        for x in range(len(columns)):
            if x & (1 << i):
                table[x] ^= table[x ^ (1 << i)]
    return table


@cache
def planes(size):
    return [
        (x, y, z, x ^ y ^ z)
        for x, y, z in combinations(range(size), 3)
        if x ^ y ^ z > z
    ]


def plane_sum(table, plane):
    x, y, z, w = plane
    return table[x] ^ table[y] ^ table[z] ^ table[w]


def surplus(table):
    values = {0} | {plane_sum(table, p) for p in planes(len(table))}
    k = len(echelon(values))
    return k, len(values), len(values) - 1 - comb(k + 1, 2)


def tensor(left, right, width):
    return sum(right << (i * width) for i in bits(left))


def direct(beta, gamma, r, q):
    """Solve the original constraints on T, with no quotient computation."""
    b, g = evaluate(beta), evaluate(gamma)

    def rows():
        for p in planes(len(b)):
            h = plane_sum(g, p)
            if h:
                for i in p[1:]:
                    yield tensor(b[p[0]] ^ b[i], h, q)

    forms = list(orthogonal(rows(), r * q))
    # Each entry is the vector of values of all T on beta(z_A), against
    # all coordinate vectors of Q. Its common kernel is the radical.
    images = []
    for entry in beta:
        packed = 0
        for form in forms:
            value = 0
            for i in bits(entry):
                value ^= form >> (q * i)
            packed = (packed << q) | (value & ((1 << q) - 1))
        images.append(packed)
    return len(forms), images


def multiply(vector, subset):
    return sum(1 << (i | subset) for i in bits(vector) if not i & subset)


def quotient(beta, gamma):
    """Independently compute W and the multiplication test for J."""
    size = len(beta)
    aug = range(1, size)
    square = [i for i in aug if i.bit_count() >= 2]
    cube = [i for i in square if i.bit_count() >= 3]
    w = echelon(
        multiply(relation, monomial)
        for columns, domain, factors in ((beta, aug, square), (gamma, square, aug))
        for relation in kernel(columns, domain)
        for monomial in factors
    )
    dual = [v for v in orthogonal(w.values(), size) if v & sum(1 << i for i in cube)]
    assert len(dual) == len(cube) - len(w)
    images = [0]
    for a in aug:
        image = 0
        for b in square:
            for ell in dual:
                image <<= 1
                if not a & b:
                    image |= (ell >> (a | b)) & 1
        images.append(image)
    return len(dual), images


def check(beta, gamma, offset=None):
    """Compare both radicals as subspaces and record the power filtration."""
    r, q = len(echelon(beta)), len(echelon(gamma))
    size = len(beta)
    assert size == len(gamma) and size.bit_count() == 1
    assert beta[0] == gamma[0] == 0
    assert all(x < 1 << r for x in beta) and all(x < 1 << q for x in gamma)
    dimension, original = direct(beta, gamma, r, q)
    predicted, algebra = quotient(beta, gamma)
    assert dimension == predicted
    domain = range(1, size)
    assert len(echelon(original)) == len(echelon(algebra))
    for relation in kernel(original, domain):
        value = 0
        for a in bits(relation):
            value ^= algebra[a]
        assert not value
    powers = [
        len(echelon(original[a] for a in domain if a.bit_count() >= j))
        for j in range(1, size.bit_length())
    ]
    b, g = evaluate(beta), evaluate(gamma)
    if offset is None:
        offset = [0] * size
    old = [(x << r) | y for x, y in zip(g, offset, strict=True)]
    table = old + [x ^ y for x, y in zip(old, b, strict=True)]
    k, count, extra = surplus(table)
    assert k == r + q and extra >= surplus(old)[2] >= 0
    if dimension:
        assert extra >= 14
    if len(powers) > 1 and powers[1]:
        assert extra >= 889
    return {
        "inputs": size.bit_length(),
        "r": r,
        "q": q,
        "dimension": dimension,
        "powers": powers,
        "values": count,
        "surplus": extra,
    }


def coordinates(size, indices):
    columns = [0] * size
    for j, index in enumerate(indices):
        columns[index] = 1 << j
    return columns


def canonical():
    results = []
    for d in (3, 4, 5):
        size = 1 << d
        for full in (False, True):
            beta = coordinates(
                size, (i for i in range(1, size) if full or i.bit_count() <= d - 2)
            )
            gamma = coordinates(
                size,
                (
                    i
                    for i in range(1, size)
                    if 2 <= i.bit_count() <= (d if full else d - 1)
                ),
            )
            answer = check(beta, gamma)
            assert answer["dimension"] == size - 1 - d - comb(d, 2)
            assert answer["powers"] == [
                sum(comb(d, i) for i in range(j, d - 1)) for j in range(1, d + 1)
            ]
            if full or d >= 4:
                assert answer["values"] == len(planes(2 * size)) + 1
            else:
                assert answer["surplus"] == 14
            if full and d == 4:
                assert answer["surplus"] == 889
            results.append(answer)
    return results


def census():
    counts = Counter()
    for b in range(128):
        beta = coordinates(8, (i + 1 for i in bits(b)))
        for g in range(16):
            gamma = coordinates(8, ((3, 5, 6, 7)[i] for i in bits(g)))
            result = check(beta, gamma)
            counts[result["dimension"]] += 1
    assert counts == {0: 2016, 1: 32}
    return dict(counts)


def mixed_columns():
    """Non-coordinate kernels including linear combinations across degrees."""
    rng = Random(8675309)

    def sample(domain):
        rng.shuffle(domain)
        width = rng.randrange(1, len(domain) + 1)
        columns = coordinates(16, domain[:width])
        for i in domain[width:]:
            columns[i] = rng.getrandbits(width)
        return columns, width

    counts = Counter()
    for _ in range(256):
        beta, width = sample(list(range(1, 16)))
        gamma, _ = sample([i for i in range(16) if i.bit_count() >= 2])
        answer = check(beta, gamma, [rng.getrandbits(width) for _ in range(16)])
        counts[answer["dimension"]] += 1
    assert len(counts) >= 3
    return dict(counts)


def triangles():
    """Direct counts for every labelled graph on five vertices."""
    edges = list(combinations(range(5), 2))
    maxima = [0] * (len(edges) + 1)
    for graph in range(1 << len(edges)):
        selected = {edges[i] for i in bits(graph)}
        total = sum(
            set(combinations(triple, 2)) <= selected
            for triple in combinations(range(5), 3)
        )
        e = len(selected)
        maxima[e] = max(maxima[e], total)
    for e, maximum in enumerate(maxima):
        a = max(i for i in range(1, 6) if comb(i, 2) <= e)
        assert maximum == comb(a, 3) + comb(e - comb(a, 2), 2)
    return maxima


def rises(s):
    if not s & 1:
        yield s | 1
    for i in range(7):
        if s >> i & 3 == 1:
            yield s ^ (3 << i)


def adjacent_matching(lower, upper):
    """A matching of valid rises covering the smaller of two ranks."""
    owners = {}

    def insert(s, seen):
        for t in rises(s):
            if t in seen:
                continue
            seen.add(t)
            if t not in owners or insert(owners[t], seen):
                owners[t] = s
                return True
        return False

    for s in lower:
        insert(s, set())
    assert set(owners) <= set(upper)
    assert len(owners) == len(set(owners.values())) == min(len(lower), len(upper))
    return {s: t for t, s in owners.items()}


def chains():
    """Construct and independently check a cover of all subsets by 14 chains."""
    levels = [[] for _ in range(37)]
    for s in range(256):
        levels[sum(i + 1 for i in bits(s))].append(s)
    successor = {}
    for lower, upper in pairwise(levels):
        successor.update(adjacent_matching(lower, upper))
    starts = sorted(set(range(256)) - set(successor.values()))
    result = []
    for s in starts:
        chain = [s]
        while s in successor:
            t = successor[s]
            assert t in rises(s)
            chain.append(t)
            s = t
        assert len(set(chain) & set(levels[18])) == 1
        result.append(chain)
    assert len(result) == len(levels[18]) == 14
    assert sorted(s for chain in result for s in chain) == list(range(256))
    return result


def tetrads():
    """Every labelled doubly even self-dual binary code on eight coordinates."""
    codes = set()
    partitions = [s for s in range(256) if s & 1 and s.bit_count() == 4]
    for triple in combinations(partitions, 3):
        if any((s & t).bit_count() != 2 for s, t in combinations(triple, 2)):
            continue
        code = [0, 255]
        for s in triple:
            code += [t ^ s for t in code]
        if len(set(code)) != 16:
            continue
        assert Counter(t.bit_count() for t in code) == {0: 1, 4: 14, 8: 1}
        codes.add(tuple(sorted(code)))
    assert len(codes) == 30
    return len(codes)


def assignment_spaces(m):
    """Enumerate affine families of onto assignments in one-hot coordinates."""
    large = {}
    for word in product(range(3), repeat=m):
        if len(set(word)) != 3:
            continue
        code = sum(1 << (3 * i + value) for i, value in enumerate(word))
        large[code] = {i for i, value in enumerate(word) if word.count(value) == 3}

    # The smallest point is the base. The least point outside each smaller
    # flat is the next generator, so every flat is visited exactly once.
    counts = Counter()
    common = Counter()
    candidates = sorted(large)

    def extend(flat, remaining):
        rank = len(flat).bit_length() - 1
        counts[rank] += 1
        if set.intersection(*(large[x] for x in flat)):
            common[rank] += 1
        for index, point in enumerate(remaining):
            direction = point ^ flat[0]
            translate = [x ^ direction for x in flat]
            if min(translate) != point or not all(x in large for x in translate):
                continue
            if any(x in flat for x in translate):
                continue
            extend(flat + translate, remaining[index + 1 :])

    for index, base in enumerate(candidates):
        extend([base], candidates[index + 1 :])
    assert max(counts) == m - 2
    if m == 5:
        assert max(common) == 2
    return {"all": dict(counts), "common_large_site": dict(common)}


def real_span(rows):
    """Produce reduced equations over the rationals in six coordinates."""
    matrix = [list(map(Fraction, row)) for row in rows]
    rank = 0
    for col in range(6):
        pivot = next((i for i in range(rank, len(matrix)) if matrix[i][col]), None)
        if pivot is None:
            continue
        matrix[rank], matrix[pivot] = matrix[pivot], matrix[rank]
        divisor = matrix[rank][col]
        row = matrix[rank] = [x / divisor for x in matrix[rank]]
        for i, other in enumerate(matrix):
            if i != rank:
                matrix[i] = [
                    x - other[col] * y for x, y in zip(other, row, strict=True)
                ]
        rank += 1
    return matrix[:rank]


def cell_signs():
    """All normalized signs for four positions of a single outside site."""
    result = {}
    unit = [[int(i == j) for i in range(6)] for j in range(6)]
    for a, b in product(range(2), repeat=2):
        keep = []
        for d, e, f, g in product(range(2), repeat=4):
            rows = []
            for s, t in product(range(2), repeat=2):
                row = unit[s][:]
                row[t + 2] = (-1) ** (d * s * t)
                row[4] = (-1) ** (0, e, f, g)[2 * s + t]
                row[5] = row[4] * (-1) ** (a * s + b * t)
                rows.append(row)
            basis = real_span(rows)

            def forced(vector, basis=basis):
                return len(real_span([*basis, vector])) == len(basis)

            if any(forced(row) for row in unit):
                continue
            if any(
                forced([x + sign * y for x, y in zip(u, v, strict=True)])
                for u, v in combinations(unit, 2)
                for sign in (-1, 1)
            ):
                continue
            if (a, b) == (0, 1):
                assert forced([0, 0, 0, 1, -1, -1])
            elif (a, b) == (1, 0):
                assert forced([0, 1, 0, 0, -1, -1])
            else:
                assert (a, b) == (1, 1) and forced([1, 1, 1, 1, 0, 0])
            keep.append(f"{d}{e}{f}{g}")
        result[f"{a}{b}"] = keep
    assert result == {
        "00": [],
        "01": ["1010", "1111"],
        "10": ["1101", "1110"],
        "11": ["0011", "0101"],
    }
    return result


def forests(remaining, first=""):
    """Disjoint unions of paths and the permitted forks, up to order."""
    for family, smallest in (("A", 1), ("D", 4), ("E", 6)):
        for size in range(smallest, remaining + 1):
            name = f"{family}{size}"
            if name < first:
                continue
            if size == remaining:
                yield (name,)
            else:
                for tail in forests(remaining - size, name):
                    yield (name, *tail)


def gram_inverse(components):
    """Build 2I minus adjacency from fork arm lengths and invert exactly."""
    vertices = 0
    rows = [
        [Fraction(2 * (i == j)) for j in range(8)]
        + [Fraction(i == j) for j in range(8)]
        for i in range(8)
    ]
    for name in components:
        n = int(name[1:])
        lengths = {"A": (n - 1,), "D": (1, 1, n - 3), "E": (1, 2, n - 4)}[name[0]]
        center = vertices
        vertices += 1
        for length in lengths:
            parent = center
            for _ in range(length):
                rows[parent][vertices] = rows[vertices][parent] = Fraction(-1)
                parent = vertices
                vertices += 1
    assert vertices == 8
    determinant = Fraction(1)
    for i in range(8):
        pivot = rows[i][i]
        assert pivot > 0
        determinant *= pivot
        row = rows[i] = [value / pivot for value in rows[i]]
        for j, other in enumerate(rows):
            if j != i and other[i]:
                rows[j] = [x - other[i] * y for x, y in zip(other, row, strict=True)]
    assert determinant.denominator == 1
    return int(determinant), [row[8:] for row in rows]


def gram_candidates():
    """Necessary metric tests for the signed rows of a four-site class."""
    records = {}
    targets = {}
    for components in forests(8):
        det, inverse = gram_inverse(components)
        if isqrt(det) ** 2 != det:
            continue
        name = "+".join(components)
        scaled = [[int(x * det) for x in row] for row in inverse]
        assert all(
            x * det == u
            for row, r in zip(inverse, scaled, strict=True)
            for x, u in zip(row, r, strict=True)
        )
        values = set()
        for tail in product((-1, 1), repeat=7):
            z = (1, *tail)
            image = [sum(x * y for x, y in zip(z, row, strict=True)) for row in scaled]
            if sum(x * y for x, y in zip(z, image, strict=True)) == 4 * det:
                values.add(abs(sum(image)))
        values.discard(0)
        records[name] = len(values)
        if len(values) >= 8:
            targets[name] = sum(map(sum, inverse))
    assert len(records) == 17
    assert targets == {
        "A1+A1+D6": 56,
        "A1+A7": Fraction(85, 2),
        "A1+E7": 200,
        "D8": 140,
    }
    for a, b in combinations(targets.values(), 2):
        ratio = a / b
        test = ratio.numerator * ratio.denominator
        assert isqrt(test) ** 2 != test
    return {
        "candidate_norms": {k: str(v) for k, v in targets.items()},
        "distinct_values": records,
    }


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    print(
        json.dumps(
            {
                "canonical": canonical(),
                "monomial_three_data_bits_by_dimension": census(),
                "mixed_four_data_bits_by_dimension": mixed_columns(),
                "triangle_maxima_five_vertices": triangles(),
                "eight_arm_chains": chains(),
                "eight_arm_codes": tetrads(),
                "triangle_assignments": {m: assignment_spaces(m) for m in (4, 5)},
                "single_block_signs": cell_signs(),
                "gram_matrices": gram_candidates(),
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
