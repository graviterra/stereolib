"""Verify box covering witnesses and exclude fourteen boxes in dimension six.

Run without arguments for deterministic JSON. The lower bounds through
dimension five are proved in flex-boxes.tex. The finite exclusion here
uses only the elementary slicing bounds and those lower bounds.
"""

import argparse
import json
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product

ALPHABET = "0123"
WITNESSES = {
    1: "0 1",
    2: "00 11 22",
    3: "000 111 222 333",
    4: "0000 0011 0101 1001 1110 2222 3333",
    5: "01001 01122 00210 10033 10101 11210 22022 22133 33300 33311",
    6: (
        "033300 201102 010220 233312 001120 312033 210202 133321 "
        "101111 122000 222021 022012 110211 300233 321133"
    ),
}
SEVEN = (1 << 7) - 1
PROFILES = ((3, 3, 1, 0), (3, 2, 2, 0), (3, 2, 1, 1), (2, 2, 2, 1))


def covers(row, word):
    return all(a != b for a, b in zip(row, word, strict=True))


def check_witness(k, text):
    rows = text.split()
    if any(len(r) != k or not set(r) <= set(ALPHABET) for r in rows):
        raise ArithmeticError("malformed covering row")
    counts = Counter(
        sum(covers(row, word) for row in rows)
        for word in product(ALPHABET, repeat=k)
    )
    if counts[0] or sum(n * c for n, c in counts.items()) != len(rows) * 3**k:
        raise ArithmeticError(f"invalid cover in dimension {k}")
    return {
        "dimension": k,
        "boxes": len(rows),
        "rows": rows,
        "words_by_multiplicity": {str(n): counts[n] for n in sorted(counts)},
    }


def bits(mask):
    """Indices of set bits, starting with the least significant."""
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def partitions(available, sizes, lower=0):
    """Cells as row masks, increasing numerically within each fixed size."""
    if not sizes:
        if available:
            raise ArithmeticError("unassigned rows")
        yield ()
        return
    for subset in combinations(bits(available), sizes[0]):
        cell = sum(1 << i for i in subset)
        if cell < lower:
            continue
        bound = cell if len(sizes) > 1 and sizes[1] == sizes[0] else 0
        for rest in partitions(available ^ cell, sizes[1:], bound):
            yield (cell,) + rest


def symbol(column, i):
    return ALPHABET[next(j for j, mask in enumerate(column) if mask >> i & 1)]


def compatible(a, b):
    # Deleting two cells leaves a cover in dimension two, requiring three rows.
    return all((x | y).bit_count() <= 4 for x in a for y in b)


def intersection_key(a, b):
    """Canonical 4 by 4 table under independent permutations of its axes."""
    return min(
        tuple(sorted(tuple((x & y).bit_count() for x in order) for y in b))
        for order in permutations(a)
    )


def seven_row_covers():
    for i, shape in enumerate(PROFILES):
        first = next(partitions(SEVEN, shape))
        candidates = [
            col for profile in PROFILES[i:] for col in partitions(SEVEN, profile)
            if compatible(first, col)
        ]
        # For the fixed first column, the table determines the second up to symmetry.
        cases = {intersection_key(first, col): col for col in candidates}
        for second in cases.values():
            choices = [col for col in candidates if compatible(second, col)]
            for third, fourth in combinations_with_replacement(choices, 2):
                cols = (first, second, third, fourth)
                if all(x | y | z | w != SEVEN for x, y, z, w in product(*cols)):
                    yield tuple("".join(symbol(col, r) for col in cols) for r in range(7))


class Space:
    """Words and sets of words in lexicographic order, with one bit per word."""

    def __init__(self, k):
        self.words = ["".join(w) for w in product(ALPHABET, repeat=k)]
        self.full = (1 << len(self.words)) - 1
        self.hit = [
            sum(1 << i for i, v in enumerate(self.words) if covers(w, v))
            for w in self.words
        ]

    def boxes(self, rows):
        return [self.hit[self.words.index(row)] for row in rows]

    def extensions(self, rows, count):
        """Enumerate necessary candidates for the new cell of size count."""
        seen = multiple = 0
        for box in self.boxes(rows):
            multiple |= seen & box
            seen |= box
        if seen != self.full:
            raise ArithmeticError("the projected rows do not cover")

        # The new cell is of maximum permitted size. No two added rows can
        # agree in a cell that is already one short of this size.
        allowed = [self.full] * len(self.words)
        for j, col in enumerate(zip(*rows, strict=True)):
            for letter, size in Counter(col).items():
                if size == count - 1:
                    group = sum(1 << i for i, w in enumerate(self.words) if w[j] == letter)
                    for i in bits(group):
                        allowed[i] &= ~group

        def walk(remaining, possible, left):
            if left == 1:
                # Coverage is symmetric. Intersect the lists of rows hitting
                # each remaining obligation, stopping at the first empty list.
                while remaining and possible:
                    bit = remaining & -remaining
                    possible &= self.hit[bit.bit_length() - 1]
                    remaining -= bit
                for i in bits(possible):
                    yield (i,)
                return

            choices = possible
            if remaining:
                pivot = (remaining & -remaining).bit_length() - 1
                choices &= self.hit[pivot]
            for i in bits(choices):
                # Branch on the first member of this solution hitting the pivot.
                # Earlier candidates are excluded only for this pivot.
                possible ^= 1 << i
                for rest in walk(remaining & ~self.hit[i], possible & allowed[i], left - 1):
                    yield (i,) + rest

        yield from walk(seen ^ multiple, self.full, count)


def ten_row_covers(space, rows):
    boxes = space.boxes(rows)
    holes = {}
    for deleted in range(SEVEN + 1):
        missing = space.full
        for i in bits(SEVEN ^ deleted):
            missing &= ~boxes[i]
        holes[deleted] = missing

    for a, b, c in space.extensions(rows, 3):
        extra = space.hit[a] | space.hit[b] | space.hit[c]
        for shape in ((3, 3, 1), (3, 2, 2)):
            for col in partitions(SEVEN, shape):
                if any(holes[cell] & ~extra for cell in col):
                    continue
                old = tuple(row + symbol(col, i) for i, row in enumerate(rows))
                yield old + tuple(space.words[i] + "3" for i in (a, b, c))


def relabeling_key(rows):
    """Equality implies equivalence. A complete isomorphism test is unnecessary."""
    columns = tuple(zip(*rows, strict=True))
    sizes = [Counter(col) for col in columns]
    ranks = [tuple(sorted(s[x] for x, s in zip(r, sizes, strict=True))) for r in rows]

    def encode(blocks):
        order = sum(blocks, ())
        out = []
        for column in columns:
            cells = [0] * 4
            for i, r in enumerate(order):
                cells[int(column[r])] |= 1 << i
            out.append(tuple(sorted(cells)))
        return tuple(sorted(out))

    # Split large ties before permuting to keep the enumeration small.
    splits = columns if max(Counter(ranks).values()) > 4 else [("0",) * len(rows)]
    keys = []
    for split in splits:
        groups = {}
        for i, rank in enumerate(ranks):
            groups.setdefault((rank, split[i]), []).append(i)
        orders = product(*(permutations(groups[g]) for g in sorted(groups)))
        keys.append(min(map(encode, orders)))
    return min(keys)


def certificate():
    sizes = (2, 3, 4, 7, 10, 15)
    if {k: len(v.split()) for k, v in WITNESSES.items()} != dict(enumerate(sizes, 1)):
        raise ArithmeticError("missing dimension or incorrect number of boxes")
    witnesses = [check_witness(k, text) for k, text in WITNESSES.items()]
    sevens = list(seven_row_covers())
    four = Space(4)
    tens = [rows for base in sevens for rows in ten_row_covers(four, base)]
    representatives = {relabeling_key(rows): rows for rows in tens}
    counts = (len(sevens), len(tens), len(representatives))
    if counts != (98, 299, 8):
        raise ArithmeticError(f"unexpected enumeration counts {counts}")

    five = Space(5)
    for rows in representatives.values():
        candidate = next(five.extensions(rows, 4), None)
        if candidate is not None:
            raise ArithmeticError(f"unresolved extension of {rows} by {candidate}")
    return {
        "upper_bounds": witnesses,
        "fourteen_row_exclusion": {
            "seven_row_cases": len(sevens),
            "ten_row_cases": len(tens),
            "ten_row_representatives": len(representatives),
            "surviving_four_row_extensions": 0,
        },
    }


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    print(json.dumps(certificate(), indent=2))
