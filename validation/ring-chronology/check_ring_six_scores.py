"""Six labels, zero or one extra link. Verify the forced full cut.

For each representative choice of local words use one real variable per
(label, realized link ratios), and another for c. Each comparison requires
a signed zero on both sides (include c on the exterior). The complete
signed sums on the two sides can meet only at zero, with just one
orientation up to reversal on each. No magnitude grid is used.
"""

import json
from collections import Counter
from itertools import combinations, permutations, product

from check_ring_remote_masks import (
    CUTS,
    ELIGIBLE,
    PHASES,
    WIDTH,
    blocks,
    charge,
    constant,
    fixed_point,
    partitions,
    restrictions,
    verify,
)
from ring_sign_basis import SIGNS, impose, self_test, variables

LABELS = range(6)
BIG = CUTS.index(60)


def permute(mask, order):
    return sum(1 << order[i] for i in LABELS if mask & (1 << i))


GROUP = [(0, 1) + r for r in permutations((2, 3, 4, 5)) if r[0] ^ r[1] == 1]


def profiles():
    """Orbit representatives of (label, secondary form), fixing the root."""
    yield None, 0
    unseen = set(product(LABELS, (3, 12, 48)))
    while unseen:
        i, mask = min(unseen)
        unseen -= {(g[i], permute(mask, g)) for g in GROUP}
        yield i, mask


def representatives(rows, label, mask):
    """Relabel and translate phases by any zero-charge word."""
    maps = []
    for g in GROUP:
        if mask and (g[label] != label or permute(mask, g) != mask):
            continue
        cuts = [CUTS.index(permute(c, g)) for c in CUTS]
        for q in PHASES:
            if charge(q):
                continue
            phases = [PHASES.index(permute(p, g) ^ q) for p in PHASES]
            maps.append((cuts, phases))

    remaining = {tuple(blocks(row)) for row in rows}
    for cover in sorted(remaining):
        if cover not in remaining:
            continue
        yield cover
        for cuts, phases in maps:
            result = [0] * len(CUTS)
            for t, image in enumerate(phases):
                for h, cells in enumerate(cover):
                    if cells & (1 << t):
                        result[cuts[h]] |= 1 << image
                        break
            remaining.discard(tuple(result))


def table(cover, label, mask):
    indices = {}
    tags = [(None, 0, 0)]  # column zero is c, always first in its row
    for i in LABELS:
        for p in PHASES:
            code = (p & mask).bit_count() % 2 if i == label else 0
            tag = (i, p >> i & 1, code)
            if tag not in tags:
                tags.append(tag)
            indices[i, p] = tags.index(tag)
    pairs = []
    for t, p in enumerate(PHASES):
        cut = next(c for c, cells in zip(CUTS, cover, strict=True) if cells & (1 << t))
        left = (0,) + tuple(indices[i, p] for i in LABELS if cut & (1 << i))
        right = tuple(indices[i, p] for i in LABELS if not cut & (1 << i))
        pairs.append((left, right))
    return tags, pairs


def signings(row, fixed):
    """Negative indices address a reversed copy, column 0 is always fixed if used."""
    return [
        tuple(i * sign for i, sign in zip(row, signs, strict=True))
        for signs in product(*[(1,) if i in fixed else SIGNS for i in row])
    ]


def plan(n, pairs):
    remaining = sorted({row for pair in pairs for row in pair})
    components = [{i} for i in range(n)]
    while remaining:
        freq = Counter(i for row in remaining for i in row)
        row = min(remaining, key=lambda r: (len(r), -sum(freq[i] for i in r)))
        remaining.remove(row)
        # One free sign per connected component of earlier supports.
        joined = set()
        fixed = set()
        for i in row:
            if i not in joined:
                fixed.add(i)
                joined.update(components[i])
        for i in joined:
            components[i] = joined
        yield row, signings(row, fixed), signings(row, {row[0]})


def signed_sums(forms, row):
    sums = {0}
    for i in row:
        sums = {x + forms[i] for x in sums} | {x - forms[i] for x in sums}
    return sums


def feasible(tags, pairs, counts):
    checks = list(plan(len(tags), pairs))
    distinct = {(i, j) for left, right in pairs for i in left for j in right}
    distinct.update(
        (i, j) for i, j in combinations(range(len(tags)), 2) if tags[i][0] == tags[j][0]
    )

    def search(forms, scale, step):
        counts["nodes"] += 1
        mag = tuple(map(abs, forms))
        if len(set(mag)) < len(mag) and any(mag[i] == mag[j] for i, j in distinct):
            return False
        signed = forms + tuple(-x for x in forms[:0:-1])
        for row, _, full in checks[:step]:
            # With nonzero terms two projectively different zeros require
            # at least four entries. Four split into two cancelling pairs.
            if len(row) == 4:
                a, b, c, d = (mag[i] for i in row)
                if (a == b and c == d) or (a == c and b == d) or (a == d and b == c):
                    return False
            elif len(row) > 4 and sum(sum(signed[i] for i in v) == 0 for v in full) > 1:
                return False
        if step == len(checks):
            counts["balanced"] += 1
            sums = {r: signed_sums(forms, r) for r, _, _ in checks}
            return not any((sums[left] & sums[right]) - {0} for left, right in pairs)
        _, choices, _ = checks[step]
        expressions = [sum(signed[i] for i in v) for v in choices]
        if 0 in expressions:
            return search(forms, scale, step + 1)
        for expression in expressions:
            result = impose(forms, scale, expression)
            if result is not None and search(*result, step + 1):
                return True
        return False

    return search(variables(len(tags)), 1, 0)


def main():
    self_test()
    covers = set(partitions([0] * len(CUTS), ELIGIBLE.copy()))
    verify(covers)
    original = {sum(x << (h * WIDTH) for h, x in enumerate(c)) for c in covers}
    report = []
    for label, mask in profiles():
        rows = original
        if mask:
            odd, bad = restrictions(label, mask)
            rows = fixed_point(
                {r for r in original if constant(r, odd)}, [(label, bad)], project=True
            )
        counts = Counter(nodes=0, balanced=0, tested=0, full=0)
        for cover in representatives(rows, label, mask):
            if cover[BIG] == ELIGIBLE[BIG]:
                counts["full"] += 1
                continue
            counts["tested"] += 1
            if feasible(*table(cover, label, mask), counts):
                raise AssertionError(f"Unexcluded cover {cover} with {label}, {mask}")
        report.append(
            dict(label=label, mask=mask, covers=len(rows), **counts, survivors=0)
        )
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
