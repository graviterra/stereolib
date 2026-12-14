"""Exhaust all 256 three-site tables and intersect their real spans with the sign cube.

The four words are 000, 011, 101, 110 in displayed order. Pin the first arm
of the first site positive in each row. Bits 2r and 2r+1 of the table number
reverse the pairs at the second and third sites in row r, starting at r = 0.
In a signing mask, bit zero represents the first arm. A set bit means negative.
Only Python's standard library is needed.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
import json


WORDS = ("000", "011", "101", "110")
CUBE = tuple(tuple(1 - 2 * ((m >> j) & 1) for j in range(6)) for m in range(64))


def table(number):
    rows = []
    for r, word in enumerate(WORDS):
        a = (number >> (2 * r)) & 1
        b = (number >> (2 * r + 1)) & 1
        bits = [(s, s ^ int(x)) for s, x in zip((0, a, b), word, strict=True)]
        rows.append(tuple(1 - 2 * v for pair in bits for v in pair))
    return rows


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(Fraction, row))
        for p, u in basis.items():
            scale = v[p]
            v = [a - scale * b for a, b in zip(v, u, strict=True)]
        if any(v):
            p = next(j for j, a in enumerate(v) if a)
            basis[p] = [a / v[p] for a in v]
    return len(basis)


def check(number):
    rows = table(number)
    dim = rank(rows)
    masks = [i for i, v in enumerate(CUBE) if rank([*rows, v]) == dim]
    counts = Counter("".join("1" if v[j] != v[j + 1] else "0" for j in (0, 2, 4))
                     for v in (CUBE[i] for i in masks))
    columns = Counter(tuple(x * c[0] for x in c) for c in zip(*rows, strict=True))
    shape = tuple(sorted(columns.values()))
    kind, expected_rank, expected_counts = {
        (2, 2, 2): ("triangle", 3, [2] * 4),
        (1, 1, 1, 1, 2): ("split", 4, [2, 2, 4, 4]),
        (1, 1, 1, 3): ("star", 4, [2] * 8),
    }[shape]
    if dim != expected_rank or sorted(counts.values()) != expected_counts:
        raise ArithmeticError((number, dim, counts))
    if any(word not in counts for word in WORDS):
        raise ArithmeticError("Missing input word")

    # An exact equation with all coefficients in {-1,1} forces even integer sum.
    # In the star, obtain an odd sum from a quarter of the row differences.
    normal = any(all(sum(x * y for x, y in zip(row, c, strict=True)) == 0
                     for row in rows) for c in product((-1, 1), repeat=6))
    if normal != (kind != "star"):
        raise ArithmeticError("Unexpected parity certificate")
    if kind == "star":
        sums = [sum(c[0] - x for x in c) for c in zip(*rows, strict=True)]
        if any(x % 4 for x in sums) or sum(sums) % 8 != 4:
            raise ArithmeticError("Missing odd integer witness")
    return {"kind": kind, "masks": masks}


def main():
    tables = [check(i) for i in range(256)]
    counts = Counter(item["kind"] for item in tables)
    if counts != {"triangle": 32, "split": 192, "star": 32}:
        raise ArithmeticError(counts)
    print(json.dumps({"counts": counts, "tables": tables}, separators=(",", ":")))


if __name__ == "__main__":
    main()
