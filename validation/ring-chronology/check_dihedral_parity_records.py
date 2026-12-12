"""Test one-record parity covers using perfect and near-perfect matchings of a cycle.

A template is one reference word and independent simultaneous flips on disjoint
site groups. A configuration is reported modulo rotations and reversals of the
site indices. No operation changes the letter of an individual alkene.
"""
from itertools import combinations
from math import comb


def matchings(sites):
    """Enumerate perfect matchings on an even tuple of sites."""
    if not sites:
        yield ()
        return
    for j in range(1, len(sites)):
        pair = (1 << sites[0]) | (1 << sites[j])
        rest = sites[1:j] + sites[j + 1:]
        for tail in matchings(rest):
            yield (pair, *tail)


def maximal_matchings(n):
    sites = tuple(range(n))
    if n % 2 == 0:
        yield from matchings(sites)
    else:
        for omitted in sites:
            yield from matchings(tuple(i for i in sites if i != omitted))


def bracelet(word, n):
    mask = (1 << n) - 1
    reverse = int(f"{word:0{n}b}"[::-1], 2)
    return min(((w << k) | (w >> (n-k))) & mask
               for w in (word, reverse) for k in range(n))


def flip_words(anchor, pairs):
    rows = [anchor]
    for pair in pairs:
        rows.extend([w ^ pair for w in rows])
    return rows


def one_record(n, parity):
    """Maximize the count of target orbits hit by one record containing the anchor."""
    anchor = parity  # zero or the word with a single E at site zero
    labels = {w: bracelet(w, n) for w in range(1 << n) if w.bit_count() % 2 == parity}
    target = set(labels.values())
    best = set()
    witness = ()
    for pairs in maximal_matchings(n):
        hits = {labels[w] for w in flip_words(anchor, pairs)}
        if len(hits) > len(best):
            best, witness = hits, pairs
    return len(target), len(best), witness


def four_site_orbits(n):
    return {bracelet(sum(1 << i for i in places), n)
            for places in combinations(range(n), 4)}


def main():
    for n in range(3, 11):
        results = [one_record(n, bit) for bit in (0, 1)]
        print(f"{n} sites", end=" ")
        for label, (total, best, witness) in zip(("even", "odd"), results, strict=True):
            if total == best:
                pairs = [tuple(i for i in range(n) if mask & (1 << i)) for mask in witness]
                print(f"{label} {best}/{total} {pairs}", end="  ")
            else:
                print(f"{label} {best}/{total}", end="  ")
        print()
        assert (results[0][0] == results[0][1]) == (n in (3, 5))
        assert (results[1][0] == results[1][1]) == (n in (3, 4, 5))
    for n in (7, 8):
        assert len(four_site_orbits(n)) > comb(n//2, 2)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
