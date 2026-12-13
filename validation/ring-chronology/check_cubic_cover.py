"""Exhaust the signed Walsh circuits of small cubic exact-cover encodings.

Every test is a distinct three-site mask. Each site belongs to three tests.
The two populations have one unit row for each even local pattern, except
that the second uses odd patterns at the first target test. A distinguishing
product must balance each site and contain that target an odd number of times.
Repeated factors cancel in pairs, so the first order is the minimum weight
of such a subset. Enumerate the binary kernel, not all tuples or site shifts.
"""

from collections import Counter
from itertools import count, pairwise
from math import comb


def incidence(triples):
    """Build one coordinate equation per row, naming tests by integer indices."""
    assert all(len(set(t)) == len(t) == 3 for t in triples)
    assert len(set(map(frozenset, triples))) == len(triples)
    items = sorted(set("".join(triples)))
    assert len(items) >= 6 and len(items) % 3 == 0
    fresh = count(len(triples))
    rows, ports, gaps = [], [], []
    for item in items:
        choices = [i for i, t in enumerate(triples) if item in t]
        pairs = [(next(fresh), next(fresh)) for _ in choices[1:]]
        gaps.extend(pairs)
        for a, b in pairs:
            ports.extend([[a, b], [a, b]])
        for i, choice in enumerate(choices):
            row = [choice]
            if i:
                row.append(pairs[i - 1][1])
            if i < len(pairs):
                row.append(pairs[i][0])
            if i == len(pairs) and len(choices) % 2:
                ports.append(row)
            else:
                rows.append(row)

    # A trivalent tree with the internal vertices in a path. Each port
    # acquires one incident vertex. Internal edges force equal selections.
    targets = [next(fresh) for _ in range(len(ports) - 2)]
    leaves = [targets[0], *targets, targets[-1]]
    rows.extend(row + [t] for row, t in zip(ports, leaves, strict=True))
    rows.extend([a, b] for a, b in pairwise(targets))
    assert all(len(row) in (2, 3) for row in rows)
    deficits = [row for row in rows if len(row) == 2]
    assert len(deficits) == 3 * (2 * len(triples) - 1)
    blocks = []
    for i in range(0, len(deficits), 3):
        block = [next(fresh) for _ in range(7)]
        blocks.append(block)
        pad(rows, deficits[i : i + 3], block)
    return rows, targets, gaps, blocks


def pad(rows, deficits, block):
    """Each helper fills one deficit and labels two adjacent edges of K4.

    Selected colours must form a cut. No pair is a cut, and a four-edge cut
    omits two disjoint edges. All six edges cannot form a cut either. Thus
    the helpers vanish and the four vertex tests are all off or all on.
    """
    x, y, z, a, b, c, d = block
    for row, helper in zip(deficits, (x, y, z), strict=True):
        row.append(helper)
    rows.extend([[a, b, x], [a, c, x], [a, d, y], [b, d, y], [b, c, z], [c, d, z]])


def walsh_masks(rows, flipped):
    """Recover the nonconstant spectra from the four unit rows of each mask."""
    masks = [0] * len(rows)
    for site, row in enumerate(rows):
        assert len(set(row)) == len(row) == 3
        for test in row:
            masks[test] |= 1 << site
    assert len(set(masks)) == len(rows)
    for test, mask in enumerate(masks):
        assert mask.bit_count() == 3
        for side in (0, 1):
            odd = side and test == flipped
            states = [u for u in range(8) if u.bit_count() % 2 == odd]
            spectrum = [
                sum((-1) ** (u & v).bit_count() for u in states) for v in range(8)
            ]
            assert spectrum == [4, 0, 0, 0, 0, 0, 0, -4 if odd else 4]
    return masks


def kernel(columns):
    """Eliminate the actual masks, retaining a basis of column dependencies."""
    pivots, basis = {}, []
    for i, column in enumerate(columns):
        used = 1 << i
        while column:
            pivot = column.bit_length()
            if pivot not in pivots:
                pivots[pivot] = column, used
                break
            other, combination = pivots[pivot]
            column ^= other
            used ^= combination
        else:
            basis.append(used)
    subset = 0
    yield subset
    for i in range(1, 1 << len(basis)):
        subset ^= basis[(i & -i).bit_length() - 1]  # Gray-code step
        yield subset


def observed(triples, rows, targets, gaps, blocks):
    masks = walsh_masks(rows, targets[0])
    result = Counter()
    for subset in kernel(masks):
        selected = [(subset >> i) & 1 for i in range(len(masks))]
        assert all(sum(selected[i] for i in row) % 2 == 0 for row in rows)
        for block in blocks:
            assert not any(selected[i] for i in block[:3])
            assert sum(selected[i] for i in block[3:]) in (0, 4)
        sign = selected[targets[0]]
        assert all(selected[t] == sign for t in targets)
        assert all(selected[a] ^ selected[b] == sign for a, b in gaps)
        if sign:
            choices = subset & ((1 << len(triples)) - 1)
            result[choices, subset.bit_count()] += 1
    return result


def check(name, triples, covers, first):
    rows, targets, gaps, blocks = incidence(triples)
    actual = observed(triples, rows, targets, gaps, blocks)
    items = Counter("".join(triples))
    pairs = 3 * len(triples) - len(items)
    leaves = 2 * pairs + sum(d % 2 for d in items.values())
    assert len(rows) == 15 * len(triples) + 2 * pairs + leaves - 9
    overhead = leaves - 2 + pairs
    threshold = overhead + len(items) // 3
    expected = Counter()
    exact = set()
    for choices in range(1 << len(triples)):
        counts = Counter(
            item for i, t in enumerate(triples) if choices >> i & 1 for item in t
        )
        if all(counts[item] == 1 for item in items):
            exact.add(choices)
        if all(counts[item] % 2 for item in items):
            base = overhead + choices.bit_count()
            for b in range(len(blocks) + 1):
                expected[choices, base + 4 * b] = comb(len(blocks), b)
    assert actual == expected
    assert {c for c, k in actual if k == threshold} == exact
    assert sum(actual[c, threshold] for c in exact) == len(exact) == covers
    order = min((k for _, k in actual), default=None)
    assert order == first
    print(
        f"{name} sites/tests {len(rows)} rows per population {4 * len(rows)} "
        f"threshold {threshold} exact covers {len(exact)} first {order}"
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    check("yes", ("123", "125", "134", "156", "234"), 1, 30)
    check("no", ("123", "126", "135", "145", "234"), 0, 32)
    check("multiple", ("123", "456", "124", "356", "125", "346"), 3, 42)
    check("no odd cover", ("123", "124", "156"), 0, None)
