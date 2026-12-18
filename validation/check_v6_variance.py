"""Exact replay of the six-spin calculation. Standard library, no network."""

import argparse
import hashlib
import itertools
import re
from collections import Counter
from fractions import Fraction
from pathlib import Path

STATES = tuple("".join(x) for x in itertools.product("01", repeat=6))
EDGES = tuple((i, j) for i, j in itertools.combinations(range(6), 2) if j - i != 3)
LOOPS = ("012345", "015342", "021354", "042315")
PRINTED = (
    "110100",
    "101100",
    "100110",
    "011100",
    "010110",
    "001110",
    "110010",
    "101010",
    "100101",
    "011010",
    "010101",
    "001011",
)
TEX_HASH = "3441973a5883dbf88e82a37e9f1d8c44d040fd391c32284ea3cfc419801533a6"


def require(test, message):
    if not test:
        raise ValueError(message)


def extract(path):
    """Optional check against unmodified arXiv:2011.12266v1 manuscript.tex."""
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == TEX_HASH, "unexpected TeX version")
    lines = data.decode("latin-1").splitlines()[421:433]
    found = re.findall(r"\|([+,-]{5};[+,-]{5})\s*\\rangle", "\n".join(lines))
    return tuple(
        "".join("1" if c == "+" else "0" for c in word if c in "+-") for word in found
    )


def rank(rows):
    """Exact row reduction including rectangular cases."""
    a = [list(map(Fraction, row)) for row in rows]
    if not a:
        return 0
    r = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(r, len(a)) if a[i][col]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        val = a[r][col]
        a[r] = [x / val for x in a[r]]
        for i in range(r + 1, len(a)):
            if a[i][col]:
                scale = a[i][col]
                a[i] = [x - scale * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def flip(s, i):
    return s[:i] + str(1 - int(s[i])) + s[i + 1 :]


def matching(loop, start):
    return tuple(
        sorted(
            tuple(sorted((int(loop[t]), int(loop[(t + 1) % 6]))))
            for t in range(start, 6, 2)
        )
    )


def product(m):
    def value(s):
        v = 1
        for i, j in m:
            v *= int(s[j]) - int(s[i])
        return v

    return tuple(value(s) for s in STATES)


def edge_op(i, j):
    """Four times S_i dot S_j from the longitudinal and spin-flip terms."""
    rows = []
    for index, s in enumerate(STATES):
        row = [0] * 64
        row[index] = 1 if s[i] == s[j] else -1
        if s[i] != s[j]:
            row[STATES.index(flip(flip(s, i), j))] = 2
        rows.append(row)
    return rows


def check_source(tex):
    if tex:
        require(extract(tex) == PRINTED, "support transcription")
    up = [
        [int(any(t[i] == "1" and flip(t, i) == s for i in range(6))) for s in PRINTED]
        for t in STATES
        if t.count("1") == 4
    ]
    require(rank(up) == len(PRINTED) == 12, "raising rank")
    require(
        [
            s
            for s in PRINTED
            if any(s[i] == "0" and flip(s, i) == "110011" for i in range(6))
        ]
        == ["110010"],
        "one row",
    )
    print("Displayed support: rank(S+) = 12/12. Only 110010 raises to 110011.")


def sector_check(pairs, ops):
    """Restrict the three terms of H - E24 to a basis of five singlets."""
    p, n = zip(*[(product(a), product(b)) for a, b in pairs], strict=True)
    cols = [
        (a - c, 2 * (b - c) + a + f, -a - f, a - d, -2 * a - e + 2 * f - 3 * g)
        for a, b, c, d, e, f, g in zip(*p[:3], *n, strict=True)
    ]
    modes = list(zip(*cols, strict=True))
    gram = [[dot(a, b) for b in modes] for a in modes]
    require(
        gram
        == [
            [8, 12, 0, 0, -24],
            [12, 36, 0, 0, -36],
            [0, 0, 12, 0, 0],
            [0, 0, 0, 12, 0],
            [-24, -36, 0, 0, 108],
        ],
        "mode Gram matrix",
    )
    require(rank(gram) == 5, "five independent modes")
    zero = [i for i, s in enumerate(STATES) if s.count("1") == 3]
    up = [
        [
            int(any(t[i] == "1" and flip(t, i) == STATES[j] for i in range(6)))
            for j in zero
        ]
        for t in STATES
        if t.count("1") == 4
    ]
    require(len(zero) == 20 and rank(up) == 15, "singlet dimension")
    for mode in modes:
        require(all(i in zero or x == 0 for i, x in enumerate(mode)), "magnetization")
        require(all(dot(r, [mode[j] for j in zero]) == 0 for r in up), "singlet")
    cls = [2 if i < 3 <= j else 1 if i % 3 == 1 else 0 for i, j in EDGES]

    def shifted(x, y, z):
        # 4(H - E24), preserving magnetization.
        weights = [(x, y, z)[k] for k in cls]
        return [
            [
                sum(w * op[i][j] for w, op in zip(weights, ops, strict=True))
                + (6 * y + 2 * z) * int(i == j)
                for j in range(64)
            ]
            for i in range(64)
        ]

    for x, y, z in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]:
        block = shifted(x, y, z)
        target = [
            4 * z,
            36 * (y - x),
            12 * (y - x),
            12 * (y - x - z),
            36 * (x + 2 * y - 3 * z),
        ]
        for i, mode in enumerate(modes):
            image = [dot(row, mode) for row in block]
            for j, other in enumerate(modes):
                require(
                    dot(other, image) == (4 * target[i] if i == j else 0),
                    "shifted form",
                )
    print("Eq. (24): all 75 entries of the three shifted singlet forms agree.")
    for z, expected in [(3, (0, 0, 0, 0, 0, 0, 0)), (20, (0, 0, 1, 1, 1, 0, 0))]:
        block = shifted(10, 5, z)
        dims = []
        for k in range(7):
            idx = [i for i, s in enumerate(STATES) if s.count("1") == k]
            dims.append(len(idx) - rank([[block[i][j] for j in idx] for i in idx]))
        require(tuple(dims) == expected, "Figure 2 nullities")
        print(
            f"J3/J1 = {Fraction(z, 10)}, zero field, Eq. (24) nullities M=-3..3: {dims}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="v1 manuscript.tex from arXiv")
    check_source(parser.parse_args().source)
    all_matchings = {
        m
        for m in itertools.combinations(EDGES, 3)
        if len({v for edge in m for v in edge}) == 6
    }
    pairs = [(matching(loop, 0), matching(loop, 1)) for loop in LOOPS]
    require(
        len(all_matchings) == 8 and set(itertools.chain(*pairs)) == all_matchings,
        "matching coverage",
    )
    require(rank(map(product, all_matchings)) == 5, "matching rank")
    vectors = [tuple(a - b for a, b in zip(product(p), product(n))) for p, n in pairs]
    d = vectors[0]
    require(len(set(vectors)) == 1 and dot(d, d) == 12, "common vector")
    for s, x in zip(STATES, d):
        a, b, c = (int(s[i]) + int(s[i + 3]) for i in range(3))
        require(2 * x == (a - b) * (a - c) * (b - c), "Vandermonde")
    for sign in (1, -1):
        print("D =", sign, *(s for s, x in zip(STATES, d) if x == sign))
    print("Matching rank: 5/8. Squared norm: 12.")
    ops = [edge_op(*e) for e in EDGES]
    sector_check(pairs, ops)
    images = [[dot(row, d) for row in op] for op in ops]
    require(all(dot(v, d) == -12 for v in images), "mean exchange")
    gaps = [[int(e in p) - int(e in n) for e in EDGES] for p, n in pairs]
    columns = list(zip(*gaps))
    # Each operator in images is 4 times the physical edge operator.
    covariance = [[Fraction(dot(u, v) - 12, 192) for u in images] for v in images]
    for i, j in itertools.product(range(12), repeat=2):
        require(
            covariance[i][j] == Fraction(dot(columns[i], columns[j]), 8),
            "loop factorization",
        )
        require(dot(covariance[i], covariance[j]) == covariance[i][j], "idempotence")
    require(rank(covariance) == 3, "projection rank")
    print("Covariance: 144 exact entries, rank-3 orthogonal projection.")
    counts = Counter()
    for mask in itertools.product((0, 1), repeat=12):
        selected = {e for e, x in zip(EDGES, mask) if x}
        mats = [m for m in all_matchings if selected.issuperset(m)]
        ambiguous = rank(map(product, mats)) < len(mats)
        stationary = all(dot(g, mask) == 0 for g in gaps)
        counts[ambiguous, stationary] += 1
    require(
        counts
        == {
            (False, False): 3932,
            (True, False): 12,
            (False, True): 145,
            (True, True): 7,
        },
        "subgraphs",
    )
    print("Binary graphs: 19 ambiguous, 152 stationary, 7 both, 4096 total.")
    # 40 times (H - E) at (65,7,0.3), B=0, positive antiferromagnetic sign.
    weights = [3 if i < 3 <= j else 70 if i % 3 == 1 else 650 for i, j in EDGES]
    shifted = [
        [
            sum(w * op[i][j] for w, op in zip(weights, ops)) + 2758 * int(i == j)
            for j in range(64)
        ]
        for i in range(64)
    ]
    require(all(dot(r, d) == 0 for r in shifted) and rank(shifted) == 63, "eigenline")
    print("Zero-field model: E/k_B = -1379/20 K, rank(H - E) = 63/64.")


if __name__ == "__main__":
    main()
