"""Complete census of four-site measurements for the 24-mark ring.

Run with the standard library. Masks cover pairs of distinct dihedral
classes whose cyclic triple counts agree, with or without reversal.
"""

import sys
from collections import defaultdict
from functools import reduce
from itertools import combinations
from operator import or_
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_ring_deck_inverse import lengths, necklaces, rule
from flexible_six import require
from ring_deck_inverse import EXAMPLES, EXTRA_24, states


def rotations(w, n):
    mask = (1 << n) - 1
    return [((w >> d) | (w << (n - d))) & mask for d in range(n)]


def reflected(w, n):
    return min(rotations(int(f"{w:0{n}b}"[::-1], 2), n))


def collisions(n, pooled=False):
    # Each unordered triple up to rotation is described by three positive gaps.
    # Choose a cyclically least tuple and, for pooled data, one orientation.
    gaps = [
        (i, i + j)
        for i, end in combinations(range(1, n), 2)
        for j, k in [(end - i, n - end)]
        if (i, j, k) == min((i, j, k), (j, k, i), (k, i, j)) and (not pooled or j <= k)
    ]
    pair_groups = defaultdict(list)
    total = 0
    for w in necklaces(n):
        r = rotations(w, n)
        total += 1
        if pooled and w > reflected(w, n):
            continue
        pair_groups[bytes((w & x).bit_count() for x in r[: n // 2 + 1])].append(w)
    require(total == 699252, "missing necklaces")
    print(
        n,
        "necklaces",
        total,
        "groups by pair deck",
        len(pair_groups),
        "pooled",
        pooled,
        flush=True,
    )
    results = set()
    for words in pair_groups.values():
        if len(words) < 2:
            continue
        by_triples = defaultdict(list)
        for w in words:
            r = rotations(w, n)
            if pooled:
                key = bytes(
                    (w & r[i] & r[j]).bit_count() + (w & r[-i] & r[-j]).bit_count()
                    for i, j in gaps
                )
            else:
                key = bytes((w & r[i] & r[j]).bit_count() for i, j in gaps)
            by_triples[key].append(w)
        for group in by_triples.values():
            if len(group) > 1:
                reps = sorted({min(w, reflected(w, n)) for w in group})
                results.update(combinations(reps, 2))
    return sorted((f"{a:0{n}b}", f"{b:0{n}b}") for a, b in results)


def orbit(w):
    return {v[i:] + v[:i] for v in (w, w[::-1]) for i in range(len(w))}


def canonical(w):
    return min(orbit(w))


def flip(w):
    return "".join(str(1 - int(c)) for c in w)


def hands(y):
    return "".join(str(int(z) ^ (i % 2)) for i, z in enumerate(y))


def class_of_hand(y):
    x = hands(y)
    return min(canonical(x), canonical(flip(x)))


def letters(y):
    x = hands(y)
    n = len(x)
    result = []
    for i in range(n):
        for d in range(2, n // 2 + 1):
            plus = x[(i + d) % n] == x[(i + 1) % n]
            minus = x[i - d] == x[i - 1]
            if plus != minus:
                result.append("SR"[int(x[i]) ^ plus])
                break
        else:
            return None
    return "".join(result)


def alignments(pair):
    a, b = pair
    by_letter = defaultdict(list)
    for u in sorted(orbit(a)):
        g = letters(u)
        if g:
            by_letter[g].append(u)
    return [(u, v) for v in sorted(orbit(b)) for u in by_letter[letters(v)]]


def measure(word, offsets):
    n = len(word)
    return sum(
        all(word[(i + step * d) % n] == "1" for d in offsets)
        for step in (1, -1)
        for i in range(n)
    )


def chord(w):
    return tuple(i for i, c in enumerate(w) if c == "1")


def word(s, n=12):
    return "".join(str(int(i in s)) for i in range(n))


def antiphase(w):
    return w[12:] == flip(w[:12])


def four_sets(n):
    # All four-element subsets, canonical under rotation and reflection.
    for triple in combinations(range(1, n), 3):
        s = (0, *triple)
        if all(
            s <= tuple(sorted((step * (i - j)) % n for i in s))
            for j in s
            for step in (1, -1)
        ):
            yield s


def cover(pairs):
    # A bit in position j records a separation of the jth pair.
    def count(r, s):
        _, a, b, c = s
        return (r[0] & r[a] & r[b] & r[c]).bit_count() + (
            r[0] & r[-a] & r[-b] & r[-c]
        ).bit_count()

    data = [(rotations(int(u, 2), 24), rotations(int(v, 2), 24)) for u, v in pairs]
    return {
        s: sum(1 << i for i, (x, y) in enumerate(data) if count(x, s) != count(y, s))
        for s in four_sets(24)
    }


def twelves():
    groups = defaultdict(list)
    for w in necklaces(12):
        v = f"{w:012b}"
        if canonical(v) == v:
            groups[tuple((w & r).bit_count() for r in rotations(w, 12)[:7])].append(v)
    pairs = [p for g in groups.values() for p in combinations(g, 2)]
    assert len(pairs) == 23
    summary = []
    for p in pairs:
        rows = alignments(p)
        if rows:
            summary.append(
                (
                    len(chord(p[0])),
                    len(rows),
                    class_of_hand(p[0]) != class_of_hand(p[1]),
                )
            )
            print("12 pair", *p, summary[-1])
    assert sorted(summary) == [(4, 24, True), (6, 24, False), (8, 24, True)]


def check():
    spans = lengths(24)
    print(
        "probe edges in millipm",
        [spans[j - i, 1, 1] for i, j in combinations((0, 1, 4, 11), 2)],
    )
    mirror = EXTRA_24["mirror"]
    x, y = mirror
    require(
        y == flip(x[3:] + x[:3])
        and not any(
            y in (v[i:] + v[:i] for i in range(24)) for v in (x, flip(x[::-1]))
        ),
        "mirror",
    )
    require(rule(x)[0] == rule(y)[0] == "RRRSSSRRRSSSRRRSSSRRRSSS", "mirror labels")
    twelves()
    first, second = "010100000110", "000010001011"
    assert {((7 * i) + 1) % 12 for i in chord(first)} == set(chord(second))
    u, v = "011110110011100001001100", "001110110000110001001111"
    for a, b, m in ((first, second, 12), (u, v, 24)):
        require(
            tuple(tuple(map(int, bits)) for bits in (a, b))
            == tuple(map(states, EXAMPLES[m])),
            "fixture mismatch",
        )
    require(
        (u[13:] + u[:13], v[8:] + v[:8])
        == ("000010011000111101100111", "000011000100111100111011"),
        "P.4 correspondence",
    )
    assert letters(u) == letters(v) == "RRRRSRRSRRRRSSSSRSSRSSSS"
    assert letters(first) == letters(second) == "RRRSSRRSSRRS"
    assert [[measure(w, chord(s)) for w in (u, v)] for s in (first, second)] == [
        [2, 2],
        [2, 1],
    ]
    h, k = {0, 2, 4, 5, 7, 9}, {0, 4, 5, 7, 8, 9}
    layers = [
        {2 * i for i in k} | {(2 * (i + t) + 1) % 24 for i in h} for t in range(12)
    ]
    assert set(chord(u)) == {(20 - i) % 24 for i in layers[4]}
    assert set(chord(v)) == {(12 + i) % 24 for i in layers[0]}
    assert len({canonical(word(s, 24)) for s in layers}) == 12
    print("cross terms", [len(k & {(i - j) % 12 for i in h}) for j in range(12)])
    related = defaultdict(list)
    for t, s in enumerate(layers):
        related[tuple(len(s & {(i - j) % 24 for i in s}) for j in range(13))].append(t)
    assert [q for q in related.values() if len(q) > 1] == [[0, 4], [6, 10]]
    directed = collisions(24)
    pooled = collisions(24, pooled=True)
    assert len(directed) == 6 and len(pooled) == 68 and set(directed) <= set(pooled)
    names = {
        canonical(word(notes)): name
        for notes, name in [
            (range(6), "6-1"),
            ({0, 2, 3, 4, 5, 7}, "6-8"),
            ({0, 1, 3, 4, 5, 8}, "6-14"),
            (h, "6-32"),
        ]
    }
    s, t = (0, 1, 4, 6), (0, 1, 3, 7)
    assert len(list(four_sets(12))) == 29
    assert len(list(four_sets(24))) == 256
    for idx, (a, b) in enumerate(directed, 1):
        assert antiphase(a) and antiphase(b)

        def identify(w):
            return sorted(names[canonical(w[p::2])] for p in (0, 1))

        assert identify(a) == identify(b)
        gaps = [abs(measure(a, q) - measure(b, q)) for q in (s, t)]
        assert gaps == [[1, 0], [1, 1], [1, 0], [0, 1], [1, 1], [0, 1]][idx - 1]
        print(
            "P.", idx, identify(a), gaps, "matched placements", len(alignments((a, b)))
        )
    assert [len(alignments(p)) for p in directed] == [0, 0, 0, 96, 0, 0]
    assert tuple(sorted((canonical(u), canonical(v)))) == directed[3]
    assert tuple(sorted((canonical(hands(u)), canonical(hands(v))))) == directed[5]
    direct = cover(directed)
    assert max(mask.bit_count() for mask in direct.values()) == 4
    assert direct[s] | direct[t] == 63
    pool = cover(pooled)
    masks = set(pool.values())
    assert len(masks) == 143
    assert max(mask.bit_count() for mask in masks) == 39
    full = (1 << len(pooled)) - 1
    assert all(a | b | c != full for a, b, c in combinations(masks, 3))
    probes = [(0, 1, 3, 9), (0, 1, 4, 16), (0, 2, 8, 15), (0, 1, 5, 6)]
    assert reduce(or_, (pool[q] for q in probes)) == full
    matches = []
    for p in pooled:
        hits = alignments(p)
        if hits:
            assert class_of_hand(p[0]) != class_of_hand(p[1])
            print(
                "pooled match",
                *p,
                len(hits),
                "counts",
                [measure(w, (0, 1, 4, 11)) for w in p],
            )
            matches.append(p)
    assert len(matches) == 2
    assert tuple(map(hands, matches[1])) == EXTRA_24["pooled"]
    probes = cover(matches)
    assert probes[0, 1, 4, 11] == 3
    assert sum(mask == 3 for mask in probes.values()) == 24
    print("verified")


if __name__ == "__main__":
    require(__debug__, "run this verifier without -O")
    check()
