"""First distinguishing order of fully assigned perfect binary tetrahedral trees.

Input is the leaf word after ordering both daughters by each internal
tetrahedral sign. The default compares the rooted tree to its mirror.
No graph enumeration or chemistry library is needed.
Identical daughter subtrees can cause stereo perception to discard
the supplied fork tag. For explicit graph checks of small exports use
frame_orbit.py --stated-tetrahedra to retain those assertions.
"""

import argparse
import json
from fractions import Fraction
from functools import cache
from pathlib import Path


def height(word):
    if (
        not isinstance(word, str)
        or not word
        or set(word) - set("01")
        or len(word) & (len(word) - 1)
    ):
        raise ValueError("expected a nonempty binary word of power-of-two length")
    return len(word).bit_length() - 1


def mirror(word):
    return word[::-1].translate(str.maketrans("01", "10"))


def parity_word(h, mask=None):
    if type(h) is not int or h < 0:
        raise ValueError("expected nonnegative height")
    if mask is None:
        mask = (1 << h) - 1
    if type(mask) is not int or mask < 0 or mask.bit_length() > h:
        raise ValueError("level mask too large")
    return "".join(str((i & mask).bit_count() % 2) for i in range(1 << h))


def walsh(word):
    height(word)
    a = [1 - 2 * int(c) for c in word]
    step = 1
    while step < len(a):
        for start in range(0, len(a), 2 * step):
            for j in range(start, start + step):
                a[j], a[j + step] = a[j] + a[j + step], a[j] - a[j + step]
        step *= 2
    return a


def compare_trees(x, y):
    h = height(x)
    if h != height(y):
        raise ValueError("different heights")
    n = len(x)
    limit = h + 1

    @cache
    def kernel(u, v):
        # Numerator with denominator 2**(leaves-1), one binary swap per fork.
        if len(u) == 1:
            return (1, 1 if u == v else -1)
        mid = len(u) // 2
        a, b, c, d = u[:mid], u[mid:], v[:mid], v[mid:]
        out = [0] * (1 + min(limit, 2 * len(u) - 1))
        for sign, left, right in (
            (1, kernel(a, c), kernel(b, d)),
            (-1, kernel(a, d), kernel(b, c)),
        ):
            for i, p in enumerate(left):
                for j, q in enumerate(right[: len(out) - i]):
                    out[i + j] += p * q
                    if i + j + 1 < len(out):
                        out[i + j + 1] += sign * p * q
        return tuple(out)

    xx, xy, yy = kernel(x, x), kernel(x, y), kernel(y, y)
    kernel.cache_clear()
    energies = [
        Fraction(xx[k] + yy[k] - 2 * xy[k], 1 << (n - 1)) for k in range(limit + 1)
    ]
    if any(d < 0 for d in energies) or energies[0]:
        raise ArithmeticError("invalid squared distance")
    order = next((k for k, d in enumerate(energies) if d), None)
    ax, ay = walsh(x), walsh(y)
    path = min(
        ((j.bit_count() + 1, j) for j in range(n) if ax[j] != ay[j]), default=None
    )
    if (order is None) != (x == y) or (
        order is not None and (not path or order > path[0])
    ):
        raise ArithmeticError("path bound violated")
    out = {
        "height": h,
        "leaves": n,
        "configured_sites": 2 * n - 1,
        "equivalent": x == y,
        "first_difference": order,
        "squared_distances": {k: str(d) for k, d in enumerate(energies) if k},
        "first_single_leaf_order": None if path is None else path[0],
    }
    if path:
        mask = path[1]
        out["leftmost_path_levels"] = [i for i in range(h) if mask >> (h - 1 - i) & 1]
        out["path_means"] = [str(Fraction(a[mask], n)) for a in (ax, ay)]
    return out


def smiles(word, ring=True, reflected=False):
    """Attach to cyclohexane or Br. Reflecting flips *all* local tags."""
    height(word)

    def rec(u):
        tag = "[C@@H]" if reflected ^ (u == "1") else "[C@H]"
        if len(u) == 1:
            return tag + "(F)Cl"
        m = len(u) // 2
        return tag + "(" + rec(u[:m]) + ")" + rec(u[m:])

    return ("C1CCCCC1" if ring else "Br") + rec(word)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    src = p.add_mutually_exclusive_group(required=True)
    src.add_argument("--word")
    src.add_argument("--parity-height", type=int)
    p.add_argument("--other")
    p.add_argument("--export", type=Path)
    p.add_argument("--acyclic", action="store_true")
    args = p.parse_args()
    try:
        x = args.word if args.word is not None else parity_word(args.parity_height)
        y = mirror(x) if args.other is None else args.other
        report = compare_trees(x, y)
        if args.export:
            args.export.mkdir(exist_ok=True, parents=True)
            records = {
                "left": smiles(x, not args.acyclic),
                "right": smiles(y, not args.acyclic),
            }
            if args.other is None:
                records["mirror"] = smiles(x, not args.acyclic, reflected=True)
            for name, text in records.items():
                (args.export / (name + ".smi")).write_text(
                    text + "\n", encoding="ascii"
                )
        print(json.dumps(report, indent=2))
    except (ArithmeticError, OSError, ValueError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
