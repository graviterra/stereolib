"""A common uppercase descriptor word for arbitrary circular feature records.

A record is a nonempty list of equal-width binary strings. Reflection may
permute and complement the features by a signed involution. The CLI returns
a lossless sparse representation of the methyl chart. --expand also writes
the complete chart and alternating template state as two JSON strings.
"""

import argparse
import json
import sys
from collections import Counter
from fractions import Fraction
from math import prod
from pathlib import Path

from exact_cover import read_json
from flexible_six import require
from ring_deck_inverse import states

LEFT = "000100100001001000010111"
BASE = "000100100001011110110111"
RIGHT = "000101111011011110110111"
LABEL = "SRSRRSSRRSSRRSSRRSSRRSRS"


def validate(features, reflection):
    require(type(features) is list and len(features) > 0, "nonempty record required")
    require(
        all(type(row) is str and row and set(row) <= {"0", "1"} for row in features),
        "binary strings required",
    )
    p = len(features[0])
    require(all(len(row) == p for row in features), "unequal feature counts")
    if reflection is None:
        return list(range(1, p + 1))
    require(
        type(reflection) is list and len(reflection) == p,
        "one signed index per feature",
    )
    require(
        all(type(j) is int and 1 <= abs(j) <= p for j in reflection),
        "invalid signed index",
    )
    require(
        all(
            reflection[abs(j) - 1] == (i if j > 0 else -i)
            for i, j in enumerate(reflection, 1)
        ),
        "reflection must square to identity",
    )
    return reflection


def reflected(row, signs):
    return "".join(str(int(row[abs(j) - 1]) ^ (j < 0)) for j in signs)


def cluster_size(width):
    return 18 * (width + 1) ** 2


def slots(width, index):
    w = cluster_size(width)
    return (2 * w + 6 * index, 3 * w + 6 * (width + 1) * index, 5 * w + 6 * index)


def encode(features, reflection=None):
    """Block b has 12W tiles. Regular sites are BASE. Indices start at zero."""
    flip = validate(features, reflection)
    p = len(features[0])
    size = 12 * cluster_size(p)
    patches = {}
    for b, row in enumerate(features):
        for direction, values in ((1, row), (-1, reflected(row, flip))):
            for j, value in enumerate(values + "1"):
                if value == "1":
                    for s in slots(p, j):
                        tile = b * size + (s if direction == 1 else size - 1 - s)
                        patches[tile] = RIGHT if direction == 1 else LEFT
    return {
        "marks": 24 * len(features) * size,
        "width": p,
        "cells": len(features),
        "reflection": flip,
        "base_tile": BASE,
        "label_tile": LABEL,
        "patches": patches,
    }


def expand(code):
    tiles = {int(i): word for i, word in code["patches"].items()}
    return "".join(tiles.get(i, BASE) for i in range(code["marks"] // 24))


def write_word(code, template):
    """Stream whole tiles so a large optional export needs no extra chart copy."""
    lookup = {
        tile: "".join(map(str, states(tile))) if template else tile
        for tile in (LEFT, BASE, RIGHT)
    }
    patches = {int(i): word for i, word in code["patches"].items()}
    for i in range(code["marks"] // 24):
        sys.stdout.write(lookup[patches.get(i, BASE)])


def filtered(code):
    """Nonzero values of 2y_i − y_{i−24} − y_{i+24} without expanding y."""
    n = code["marks"]
    z = {}
    for t, word in code["patches"].items():
        for j, (a, b) in enumerate(zip(states(word), states(BASE), strict=True)):
            if a == b:
                continue
            for step, w in ((0, 2), (-24, -1), (24, -1)):
                pos = (24 * int(t) + j + step) % n
                z[pos] = z.get(pos, 0) + w * (a - b)
    return {i: v for i, v in z.items() if v}


def padded(width, query):
    require(
        len(query) > 0
        and all(type(i) is int and type(j) is int and 0 <= j < width for i, j in query),
        "use pairs of integer offsets and zero-based feature indices",
    )
    return [*query, (0, width)] if len(query) == 1 else list(query)


def probe(width, query):
    """Return the physical mark offsets of the filtered product."""
    period = 288 * cluster_size(width)
    return [
        i * period + 24 * slots(width, j)[min(r, 2)] + (34 if r == 1 else -19)
        for r, (i, j) in enumerate(padded(width, query))
    ]


def read_product(code, query):
    """Recover the source moment by dihedral averaging the filtered product."""
    d = probe(code["width"], query)
    z = filtered(code)
    n = code["marks"]
    value = sum(
        v * prod(z.get((i + e * (s - d[0])) % n, 0) for s in d[1:])
        for i, v in z.items()
        for e in (1, -1)
    )
    return Fraction(-value, 2 * code["cells"] * (2 if len(d) == 2 else 1))


def source_product(features, reflection, query):
    """An independent direct average on the input, including feature action."""
    signs = validate(features, reflection)
    entries = padded(len(features[0]), query)
    n = len(features)
    direct = [row + "1" for row in features]
    reverse = [reflected(row, signs) + "1" for row in features]
    return Fraction(
        sum(
            prod(int(rows[(i + e * s) % n][j]) for s, j in entries)
            for rows, e in ((direct, 1), (reverse, -1))
            for i in range(n)
        ),
        2 * n,
    )


def pair_score(width, constant, coefficients):
    """Twice an integer Boolean quadratic on one row with identity reversal.

    Each key is a singleton or a pair of feature indices. The returned
    weights multiply ordinary unordered outer-methyl distance counts.
    """
    require(
        type(width) is int and width > 0 and type(constant) is int,
        "integer width and constant",
    )
    weights = Counter()
    for key, value in coefficients.items():
        require(
            len(key) in (1, 2) and type(value) is int,
            "integer linear or quadratic term",
        )
        a, b = probe(width, [(0, j) for j in key])
        # Autocorrelation of the symmetric three-tile filter.
        for delta, factor in enumerate((1, -4, 6, -4, 1), -2):
            weights[b - a + 24 * delta] -= value * factor
    return {
        "marks": 288 * cluster_size(width),
        "constant": 2 * constant,
        "weights": sorted((g, c) for g, c in weights.items() if c),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record", type=Path)
    parser.add_argument("--expand", action="store_true")
    args = parser.parse_args()
    data = read_json(args.record)
    code = encode(data["features"], data.get("reflection"))
    readings = []
    for q in data.get("queries", []):
        got = read_product(code, q)
        require(
            got == source_product(data["features"], code["reflection"], q),
            "moment mismatch",
        )
        readings.append(
            {"query": q, "offsets": probe(code["width"], q), "value": str(got)}
        )
    if not args.expand:
        print(json.dumps({"ring": code, "readings": readings}, indent=2))
        return
    print('{"ring":' + json.dumps(code)[:-1] + ',"chart":"', end="")
    write_word(code, False)
    print('","states":"', end="")
    write_word(code, True)
    print('"},"readings":' + json.dumps(readings) + "}")


if __name__ == "__main__":
    main()
