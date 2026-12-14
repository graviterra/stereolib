"""Enumerate four-dimensional binary input graphs at excess three.

See paired-charts.tex. We require a bit satisfying the four-row identity
and failing on at least one sextet. Coordinates are packed low bit first. The JSON records one representative per graph,
not an enumeration of real sign systems or molecular structures.
"""

import json
from collections import Counter
from itertools import combinations, permutations

X = range(16)
D = (0, 1, 2, 4, 8, 15)
REST = tuple(x for x in X if x not in D)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def total(values):
    result = 0
    for value in values:
        result ^= value
    return result


def mask(indices):
    return sum(1 << i for i in indices)


def circuits(length):
    return [(s, mask(s)) for s in combinations(X, length) if total(s) == 0]


PLANES = circuits(4)
SIXES = circuits(6)


def interpolate(images):
    """Values of the affine function fixed by the images of 0,1,2,4,8."""
    values = [images[0]]
    for image in images[1:5]:
        values += [v ^ images[0] ^ image for v in values]
    return values


def change_of_input(six):
    change = interpolate(six)
    require(set(change) == set(X) and change[15] == six[5], "affine frame")
    return change


def rest_permutations():
    for order in permutations(D):
        change = change_of_input(order)
        yield tuple(REST.index(change[i]) for i in REST)


def normalized_words(prefix=b"", size=1):
    """Name a new independent value by the next unused unit."""
    if len(prefix) == len(REST):
        yield prefix
        return
    for b in range(1, min(8, size + 1)):
        yield from normalized_words(
            prefix + bytes([b]), 2 * size if b == size else size
        )


def normalize(values):
    """Quotient GL(3,2) by naming outputs in order of independence."""
    table = [0] * 8
    subspace = [0]
    result = bytearray()
    for b in values:
        if b == 0:
            raise ValueError("seventh zero")
        if not table[b]:
            new = [i ^ b for i in subspace]
            for j, value in enumerate(new, len(subspace)):
                table[value] = j
            subspace.extend(new)
        result.append(table[b])
    return bytes(result)


def insert(basis, vector):
    """Adjoin a vector to a binary echelon basis. Return whether new."""
    while vector:
        pivot = vector.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = vector
            return True
        vector ^= basis[pivot]
    return False


def graph(word):
    f = [0] * 16
    for i, b in zip(REST, word, strict=True):
        f[i] = b
    return f


def dependency_basis(f):
    basis = {}
    for plane, bits in PLANES:
        if total(f[i] for i in plane) == 0:
            insert(basis, bits)
    return basis


def projected_rank(f):
    """Exterior-square rank of the input directions of vanishing planes."""
    basis = {}
    for plane, _ in PLANES:
        if total(f[i] for i in plane):
            continue
        a, b, c, _ = plane
        u, v = a ^ b, a ^ c
        minors = [
            ((u >> i) & (v >> j)) ^ ((u >> j) & (v >> i))
            for i, j in combinations(range(4), 2)
        ]
        insert(basis, sum((p & 1) << i for i, p in enumerate(minors)))
    return len(basis)


def marked_graphs():
    group = set(rest_permutations())
    require(len(group) == 720, "stabilizer")
    seen = set()
    index = {}
    charts = {}
    words = raw = orbits = 0
    for word in normalized_words():
        words += 1
        rank = max(word).bit_length()
        raw += (7, 42, 168)[rank - 1]
        if word in seen:
            continue
        orbit = {normalize(word[i] for i in perm) for perm in group}
        require(min(orbit) == word and orbit.isdisjoint(seen), "overlap")
        seen.update(orbit)
        orbits += 1
        f = graph(word)
        basis = dependency_basis(f)
        if insert(basis.copy(), mask(D)):
            charts[word] = (f, basis)
            index.update(dict.fromkeys(orbit, word))
    require(raw == 7**10 and len(seen) == words, "word count")
    return charts, index, {"raw": raw, "normalized": words, "marked_orbits": orbits}


def rebase(f, six):
    moved = [f[i] for i in change_of_input(six)]
    shift = interpolate([moved[i] for i in D])
    require(shift[15] == moved[15], "sixth output")
    return normalize(moved[i] ^ shift[i] for i in REST)


def possible_marks(f, basis):
    """Every possible mark, allowing the witnessing bit to change."""
    for six, bits in SIXES:
        if total(f[i] for i in six) == 0 and insert(basis.copy(), bits):
            yield six, bits


def witnesses(f, basis):
    """Enumerate bits g modulo affine functions of (x,f(x))."""
    pivots = {}
    fixed = set(D[:5])
    for i in REST:
        if insert(pivots, f[i]):
            fixed.add(i)
    candidates = [0]
    for i in X:
        if i not in fixed:
            candidates += [m | (1 << i) for m in candidates]
    result = [
        m
        for m in candidates
        if all((m & v).bit_count() % 2 == 0 for v in basis.values())
    ]
    require(len(result) == 1 << (11 - len(pivots) - len(basis)), "nullity")
    return result


def check_extreme(f, bit, failures):
    """Check the normalized description used in the equality argument."""
    core = set.intersection(*map(set, failures))
    require(core == {0, 1, 8, 15} and bit == 1 << 15, "extreme witness")
    affine = interpolate([2, 3, 0, 0, 5])
    offsets = [f[i] ^ affine[i] for i in X]
    require({i for i in X if offsets[i]} == core, "four exceptions")
    require({offsets[i] for i in core} == {2, 3, 4, 5}, "exceptional colors")


def digits(word):
    return "".join(map(str, word))


def census():
    require((len(PLANES), len(SIXES)) == (140, 448), "input counts")
    charts, index, report = marked_graphs()
    report.update(admissible_marks=len(charts), indexed_words=len(index))
    records = []
    covered = set()
    for word, (f, basis) in charts.items():
        marks = list(possible_marks(f, basis))
        orbit = {index[rebase(f, six)] for six, _ in marks}
        require(word in orbit, "missing identity")
        representative = min(orbit)
        if representative != word:
            require(orbit <= covered, "inconsistent change of mark")
            continue
        require(orbit.isdisjoint(covered), "overlapping graph classes")
        covered.update(orbit)
        counts = []
        for bit in witnesses(f, basis):
            if not bit:
                continue
            bad = [six for six, bits in marks if (bits & bit).bit_count() % 2]
            counts.append(len(bad))
            if len(bad) == 4:
                check_extreme(f, bit, bad)
        records.append(
            {
                "word": digits(word),
                "rank": max(word).bit_length(),
                "marks": len(orbit),
                "projected_rank": projected_rank(f),
                "failures": sorted(counts),
            }
        )
    require(covered == set(charts), "incomplete quotient")
    report.update(
        graphs=len(records), by_rank=dict(Counter(r["rank"] for r in records))
    )
    counts = [n for r in records for n in r["failures"]]
    report.update(witness_histogram=dict(sorted(Counter(counts).items())))
    require(
        (report["normalized"], report["marked_orbits"]) == (1688782, 2954), "orbits"
    )
    require((len(charts), len(index)) == (492, 260725), "marks")
    require(report["by_rank"] == {2: 1, 3: 107}, "ranks")
    require(min(counts) == 4 and max(counts) == 64 and counts.count(4) == 1, "range")
    require(all(n % 2 == 0 for n in counts), "odd count")
    ranks = Counter(r["projected_rank"] for r in records)
    weights = Counter()
    for record in records:
        weights[record["projected_rank"]] += record["marks"]
    require(weights == {1: 1, 2: 1, 3: 7, 4: 42, 5: 180, 6: 261}, "projected ranks")
    report["projected_ranks"] = dict(sorted(ranks.items()))
    report["marked_projected_ranks"] = dict(sorted(weights.items()))
    report["representatives"] = records
    return report


if __name__ == "__main__":
    print(json.dumps(census(), indent=2))
