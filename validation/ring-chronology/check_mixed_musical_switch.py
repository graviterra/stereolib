"""Exact small checks for a residue-class switch in mirror-balanced chiral tables."""

from collections import Counter
from itertools import combinations, product


def word(notes, n):
    return tuple(1 if i in notes else -1 for i in range(n))


def circle(x):
    return {x[r:] + x[:r] for r in range(len(x))}


def balanced(x):
    return circle(x) | circle(tuple(-v for v in x))


def edge(x, g, i):
    return x[i] * x[(i + g) % len(x)]


def deck(x, g):
    return tuple(edge(x, g, i) for i in range(len(x)))


def marginal(rows, query):
    return Counter(tuple(r[i] for i in query) for r in rows)


def variation_count(a, b):
    return sum((a - b).values())


def check(notes, other, g, n, query):
    a = word(notes, n)
    b = word({(4 - i) % n for i in other}, n)
    assert b == tuple(x if i % g else -x for i, x in enumerate(a))
    assert all(a[g * t] == (-1) ** t for t in range(n // g))
    alternating = [
        sum((-1) ** t * a[i + g * t] for t in range(n // g)) for i in range(g)
    ]
    assert all(alternating[i] == alternating[-i] for i in range(1, g))
    aa, bb = balanced(a), balanced(b)
    assert len(aa) == len(bb) == 24
    assert not aa & bb and not aa & {r[::-1] for r in bb}
    assert all(marginal(aa, q) == marginal(bb, q) for q in combinations(range(n), 3))
    assert all(
        Counter((deck(r, g), r[i]) for r in aa)
        == Counter((deck(r, g), r[i]) for r in bb)
        for i in range(n)
    )

    def triple(rows):
        return Counter((edge(r, g, 0), r[query[0]], r[query[1]]) for r in rows)

    def moment(rows):
        return sum(edge(r, g, 0) * r[query[0]] * r[query[1]] for r in rows)

    assert all(
        sum(edge(r, g, 0) for r in rows)
        == sum(r[query[0]] * r[query[1]] for r in rows)
        == 0
        for rows in (aa, bb)
    )
    expect = (8, -8) if n == 12 else (-16, 0)
    assert (moment(aa), moment(bb)) == expect
    for rows, total in zip((aa, bb), expect):
        assert all(
            triple(rows)[u, v, w] == (24 + u * v * w * total) // 8
            for u, v, w in product((-1, 1), repeat=3)
        )
    print(n, "alternating sums", alternating, "triple moment numerators /24", expect)
    if n == 24:
        indices = (0, 1, 3, 5)

        def code(r):
            return tuple(edge(r, g, i) for i in indices)

        assert len({code(r) for r in aa}) == len({deck(r, g) for r in aa}) == 12
        for j in range(n):
            assert len({(code(r), r[j]) for r in aa}) == 24
        for i, j in combinations(range(n), 2):

            def read(rows, i=i, j=j):
                return Counter((code(r), r[i], r[j]) for r in rows)

            assert variation_count(read(aa), read(bb)) == (12 if (i - j) % g else 0)
        print("24 shifts, 12 four-bit codes, all 276 chiral pairs checked")


def chords():
    h = {0, 2, 4, 5, 7, 9}
    k = {0, 4, 5, 7, 8, 9}

    def w(t):
        return {2 * i for i in k} | {(2 * (i + t) + 1) % 24 for i in h}

    return w(0), w(4)


def musical_tables():
    first, other = chords()
    rows = [sorted(circle(word(s, 24))) for s in (first, {(4 - i) % 24 for i in other})]
    panels = [
        [(i, i + 4) for i in (0, 1, 3, 5, 2)],
        [(0, 2), (0, 8), (1, 9), (5, 11), (6, 10)],
    ]
    tables = []
    for panel in panels:
        for family in rows:
            words = []
            for x in family:
                hands = "".join("R" if y == 1 else "S" for y in x)
                pairs = "".join("Z" if x[i] == x[j] else "E" for i, j in panel)
                words.append(hands + pairs)
            tables.append({"centres": 24, "cores": [1] * 5, "words": words})
    return tables


def main():
    check({0, 1, 4, 6}, {0, 1, 3, 7}, 3, 12, (1, 2))
    check(*chords(), 4, 24, (1, 7))
    a, b, c, d = [t["words"] for t in musical_tables()]
    for i in range(24):
        assert Counter((x[i], x[24:]) for x in a) == Counter((x[i], x[24:]) for x in b)
        assert len({(x[i], x[24:]) for x in c + d}) == 48
    assert len({x[24:] for x in c + d}) == 24
    print("First panel masks the family. Second panel identifies all 24 mirror pairs.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions")
    main()
