"""Compare binary channels on one cycle under a common rotation and reversal.

JSON is a list of equal-length binary strings, one per feature. Reversal
maps i to -i and negates the channels named by --reverse-sign. Example
--eight uses four reversal-even features. No chemistry dependencies.
"""

import argparse
import json
from pathlib import Path

from odd_correlations import orbit_scores, rotations


def reverse(word):
    return word[0] + word[:0:-1]


def flip(word):
    return word.translate(str.maketrans("01", "10"))


def orbit(words, negative, cyclic):
    n = len(words[0])

    def shifts(channels):
        data = [rotations(word) for word in channels]
        return [
            sum(row << (n * j) for j, row in enumerate(group))
            for group in zip(*data, strict=True)
        ]

    values = shifts(words)
    if not cyclic:
        values += shifts(
            [
                flip(reverse(w)) if j in negative else reverse(w)
                for j, w in enumerate(words)
            ]
        )
    return values


def compare_cells(x, y, negative=(), cyclic=False):
    if not all(isinstance(z, (tuple, list)) and z for z in (x, y)):
        raise ValueError("pass two nonempty lists of binary channels")
    if (
        len(x) != len(y)
        or not all(
            isinstance(w, str) and w and not set(w) - set("01") for w in (*x, *y)
        )
        or len({len(w) for w in (*x, *y)}) != 1
    ):
        raise ValueError("expected matching shapes and nonempty binary channels")
    negative = tuple(negative)
    if any(type(k) is not int or k < 0 or k >= len(x) for k in negative):
        raise ValueError("unknown channel index")
    n = len(x[0])
    width = n * len(x)
    a, b = (orbit(z, negative, cyclic) for z in (x, y))
    same = a[0] in b
    out = {"cells": n, "features": len(x), "equivalent": same}
    out.update(orbit_scores(a, b, width, range(1, min(width, 4 if cyclic else 8) + 1)))
    if (out["first_difference"] is None) != same:
        raise ArithmeticError("moment test disagrees with direct orbit")
    if out["positions"]:
        out["positions"] = [list(divmod(i, n)) for i in out["positions"]]
    return out


def banks():
    def signs(period, predicate):
        return "".join("0" if predicate(i) else "1" for i in range(period))

    return (
        [
            signs(28, lambda i: i % 4 in (0, 1)),
            signs(28, lambda i: i % 14 in (1, 2, 12, 13)),
        ],
        [
            signs(45, lambda i: i % 9 in (0, 1, 8)),
            signs(45, lambda i: min(i % 5, -i % 5) == 1 + int(i % 3 == 1)),
        ],
    )


def example_eight():
    first, second = banks()
    x = [w * 45 for w in first] + [w * 28 for w in second]
    return x, [reverse(w) for w in x[:2]] + x[2:]


def polyene(words):
    """A CH-CH2 ring bearing one linear polyene per methine."""
    cells = []
    for i, column in enumerate(zip(*words, strict=True)):
        direction = "/"
        arm = direction
        for bit in column:
            if bit == "1":
                direction = "\\" if direction == "/" else "/"
            arm += "C=C" + direction
        cells.append(("C1" if i == 0 else "C") + "(" + arm + "F)C")
    return "".join(cells) + "1"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    src = parser.add_mutually_exclusive_group(required=True)
    src.add_argument("--eight", action="store_true")
    src.add_argument("--pair", nargs=2, type=Path)
    parser.add_argument("--reverse-sign", type=int, action="append", default=[])
    parser.add_argument("--cyclic", action="store_true")
    parser.add_argument("--export-eight", type=Path)
    args = parser.parse_args()
    if args.export_eight and not args.eight:
        parser.error("--export-eight needs --eight")
    if args.export_eight and (args.cyclic or args.reverse_sign):
        parser.error("these polyenes require reversal with every channel preserved")
    try:
        x, y = (
            example_eight()
            if args.eight
            else (json.loads(p.read_text()) for p in args.pair)
        )
        result = compare_cells(x, y, args.reverse_sign, args.cyclic)
        if args.export_eight:
            args.export_eight.mkdir(parents=True, exist_ok=True)
            for label, data in [("left", x), ("right", y)]:
                (args.export_eight / (label + ".json")).write_text(
                    json.dumps(data, indent=2) + "\n", encoding="ascii"
                )
                (args.export_eight / (label + ".smi")).write_text(
                    polyene(data) + "\n", encoding="ascii"
                )
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
