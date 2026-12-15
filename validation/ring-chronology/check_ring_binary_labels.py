"""Classify binary readings of ten vertices compatible with a given odd part.

Input: summary.json from check_ring_prism_search.py. The ten-point classes at
19 and 31 are the only allowed six-dimensional odd relation spaces for empty
four-faces. Quotient by relabellings on each side, then seek a simultaneous
labelling. A match is an explicit permutation of the ten positions.
"""

import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from math import comb
from pathlib import Path

from check_ring_mixed_tens import INDICES, counts, dependencies, require


def kernel_rows(r, tail):
    # First r+1 labels are the origin and the r unit vectors. For each
    # further label add its relation with this frame over F_2.
    return tuple(
        (1 << (r + 1 + i)) | (x << 1) | int(x.bit_count() % 2 == 0)
        for i, x in enumerate(tail)
    )


def words(rows):
    values = [0]
    for x in rows:
        values.extend([u ^ x for u in values])
    return values


def columns(rows):
    # Forget position order, preserving column multiplicities.
    return tuple(
        sorted(sum(((x >> j) & 1) << i for i, x in enumerate(rows)) for j in INDICES)
    )


@cache
def bit_actions(k):
    return [
        tuple(
            sum(((w >> i) & 1) << j for i, j in enumerate(order)) for w in range(1 << k)
        )
        for order in permutations(range(k))
    ]


def orbit(code, k):
    # Every generator with a k-column identity block is obtained by
    # choosing its positions and ordering them. Projection onto those
    # positions is bijective iff the restriction dictionary has size 2^k.
    result = set()
    for indices in combinations(INDICES, k):
        m = sum(1 << i for i in indices)
        preimage = {v & m: v for v in code}
        if len(preimage) != 1 << k:
            continue
        c = columns(tuple(preimage[1 << i] for i in indices))
        for perm in bit_actions(k):
            result.add(tuple(sorted(perm[x] for x in c)))
    return result


def representatives(r):
    k = 9 - r
    used = set()
    total = 0
    extras = sorted(set(range(1 << r)) - {0, *(1 << i for i in range(r))})
    for tail in combinations(extras, k):
        total += 1
        basis = kernel_rows(r, tail)
        key = columns(basis)
        if key in used:
            continue
        code = words(basis)
        require(
            len(set(code)) == 1 << k
            and all(x.bit_count() % 2 == 0 and x.bit_count() != 2 for x in code),
            tail,
        )
        keys = orbit(code, k)
        require(key in keys and not used.intersection(keys), tail)
        used.update(keys)
        yield tail, code
    require(total == comb((1 << r) - 1 - r, k), r)


def compatible(p, extra):
    # Precompute the complex of allowed four-sets and the candidate
    # next positions for each possible partial image.
    good = {sum(1 << j for j in group) for group in combinations(INDICES, 4)}
    for group, a in dependencies(p, extra).items():
        mask = sum(1 << j for j in group)
        for i in group:
            w = mask ^ (1 << i)
            if w not in good:
                continue
            z = tuple(int(j != i) for j in group)
            if any(sum(counts(p, a, z, t)) == 2 * p for t in range(p)):
                good.remove(w)
    next_bits = [0] * (1 << 10)
    for w in good:
        u = w
        while u:
            u = (u - 1) & w
            next_bits[u] |= w ^ u
    return good, next_bits


def match(fours, target):
    good, next_bits = target
    # For each next index prefer incident four-sets that already
    # have many assigned positions. All unused legal images are tried.
    incident = [[w for w in fours if w >> i & 1] for i in INDICES]
    assign = [0] * 10

    def mapped(w):
        return sum(assign[i] for i in INDICES if w >> i & 1)

    def search(domain, available):
        if not available:
            require(all(mapped(w) in good for w in fours), assign)
            return tuple(x.bit_length() - 1 for x in assign)
        i = max(
            (j for j in INDICES if not assign[j]),
            key=lambda j: sum(1 + (w & domain).bit_count() ** 2 for w in incident[j]),
        )
        choices = available
        for w in incident[i]:
            choices &= next_bits[mapped(w)]
            if not choices:
                return None
        while choices:
            bit = choices & -choices
            choices ^= bit
            assign[i] = bit
            answer = search(domain | (1 << i), available ^ bit)
            assign[i] = 0
            if answer is not None:
                return answer
        return None

    return search(0, (1 << 10) - 1)


def main(path):
    data = json.loads(Path(path).read_text())["ten_orbits"]
    cases = {
        p: [compatible(p, a) for a in data[str(p)]["canonical_extra_points"]]
        for p in (19, 31)
    }
    require([len(cases[p]) for p in (19, 31)] == [27, 1], path)
    records = []
    table = {}
    for r in range(4, 10):
        stats = Counter()
        for tail, code in representatives(r):
            stats["total"] += 1
            fours = [x for x in code if x.bit_count() == 4]
            matches = {p: [match(fours, target) for target in cases[p]] for p in cases}
            for p, found in matches.items():
                stats[str(p)] += int(any(found))
                stats[f"pairs_{p}"] += sum(x is not None for x in found)
            records.append(
                {
                    "rank": r,
                    "tail": tail,
                    "weights": sorted(x.bit_count() for x in code),
                    "permutations": matches,
                }
            )
        table[r] = dict(stats)
    # Equal weight enumerators need not imply compatibility. A negative
    # certificate for the second example tests just 24 choose 3 triples.
    good = cases[31][0][0]
    require(len(good) == 24, len(good))
    stars = [
        (a, b, c)
        for a, b, c in combinations(good, 3)
        if a & b & c and (a | b | c).bit_count() == 10
    ]
    require(not stars, stars)
    pair = {
        rec["tail"]: rec
        for rec in records
        if rec["rank"] == 6 and rec["tail"] in ((3, 5, 57), (3, 12, 48))
    }
    left, right = pair[3, 5, 57], pair[3, 12, 48]
    require(left["weights"] == right["weights"] == [0, 4, 4, 4, 6, 6, 6, 10], pair)
    require(any(left["permutations"][31]) and not any(right["permutations"][31]), pair)
    return {"table": table, "records": records, "covering_stars_31": len(stars)}


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: check_ring_binary_labels.py summary.json")
    print(json.dumps(main(sys.argv[1]), indent=2, sort_keys=True))
