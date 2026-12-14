"""Replay the plane constraints, augmentation quotient and eight-arm counts.

Run directly with Python 3.10 or newer. Only standard library modules are used.
Binary vectors are integers. Bit i of a group-algebra vector is the coefficient
of the squarefree monomial indexed by subset i, including bit 0 for the unit.
"""

import json
from collections import Counter
from functools import cache
from itertools import combinations, pairwise
from math import comb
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
            },
            indent=2,
            sort_keys=True,
        )
    )


if __name__ == "__main__":
    main()
