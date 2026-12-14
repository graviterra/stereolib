"""Exact sensor placement for two seven-site sign sections. Python 3.10+.

Site numbers are one-based. A query returns both signs, in order.
The report is always available for decoding, even in the fixed placement test.
"""

from collections import Counter
from itertools import combinations, product

from check_seven_columns import SECOND, WEIGHTS, report

SITES = tuple(range(1, 8))
SWITCH = (2, 5, 6, 7)
WITNESSES = ("1111000", "0100001", "1010101", "1011100", "1001011", "1011010", "1101100")


def pinned(weights):
    """Enumerate and check the complete table, pinning the first arm positive."""
    rows = {}
    for tail in product((1, -1), repeat=13):
        x = (1,) + tail
        if sum(w * s for w, s in zip(weights, x, strict=True)):
            continue
        word = report(x)
        assert word not in rows and word.count("1") % 2 == 0
        rows[word] = x[::2]  # The word and the first arms determine every second arm.
    assert len(rows) == 64
    return rows


def reverse_at(values, sites):
    return tuple(-v if i in sites else v for i, v in enumerate(values, 1))


def splits(cut, sites):
    return 0 < len(cut.intersection(sites)) < len(sites)


def cuts(first, second):
    return {word: frozenset(i for i in SITES if first[word][i - 1] != second[word][i - 1])
            for word in first}


def check_table(first, second, fixed):
    """Check the cut criterion directly against every possible pair of rows."""
    partitions = cuts(first, second)
    for word, cut in partitions.items():
        assert cut
        four = [reverse_at(x, t) for x in (first[word], second[word]) for t in ((), SITES)]
        for size in range(1, 8):
            for sites in combinations(SITES, size):
                seen = {tuple(x[i - 1] for i in sites) for x in four}
                assert len(seen) == (4 if splits(cut, sites) else 2)
        assert any(splits(cut, pair) for pair in combinations(SITES, 2))
    good = [sites for size in range(1, 8) for sites in combinations(SITES, size)
            if all(splits(cut, sites) for cut in partitions.values())]
    assert good == fixed
    return partitions


def main():
    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    a, b = pinned(WEIGHTS), pinned(SECOND)
    switched = pinned(tuple(-w if j // 2 + 1 in SWITCH else w for j, w in enumerate(SECOND)))
    assert switched == {word: reverse_at(row, SWITCH) for word, row in b.items()}
    assert a.keys() == b.keys() == switched.keys()
    standard = check_table(a, b, [(1, 2, 3, 4, 6, 7), (2, 3, 4, 5, 6, 7), SITES])
    exceptional = check_table(a, switched, [SITES])
    for i, word in zip(SITES, WITNESSES, strict=True):
        cut = exceptional[word]
        assert cut == ({i} if i != 1 else set(SITES) - {1})
        print("Only site", i, "distinguishes the witness pair for", word)

    # The 64 possible relative registrations, modulo simultaneous reversal.
    tally = Counter()
    for count in range(7):
        for flip in combinations(SITES[1:], count):
            family = {cut.symmetric_difference(flip) for cut in standard.values()}
            if frozenset() in family:
                tally["overlap"] += 1
                continue
            minimum = next(size for size in range(2, 8)
                           if any(all(splits(cut, sites) for cut in family)
                                  for sites in combinations(SITES, size)))
            tally[str(minimum)] += 1
            if minimum == 7:
                assert flip == SWITCH
    assert tally == {"overlap": 41, "5": 13, "6": 9, "7": 1}
    print("Two sites after the report. Fixed minima across registrations:", dict(tally))

    # With the original pair and NO report, find the shortest witness per row.
    rows = [(word, reverse_at(row, t)) for table in (a, b) for word, row in table.items()
            for t in ((), SITES)]
    shortest = {}
    for n in range(1, 5):
        for sites in combinations(SITES, n):
            observations = [tuple((w[i-1], row[i-1]) for i in sites) for w, row in rows]
            counts = Counter(observations)
            for j, obs in enumerate(observations):
                if counts[obs] == 1:
                    shortest.setdefault(j, n)
    assert Counter(shortest.values()) == {3: 84, 4: 172}
    print("Original pair, no report. Shortest certificates:", dict(Counter(shortest.values())))


if __name__ == "__main__":
    main()
