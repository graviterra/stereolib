"""Count formal stereochemical classes of triple-bridged octahedral rings.

Every vertex has three donors leading to each neighboring metal through
identical unoriented bridges. Vertex colours are fixed achiral labels.
A cyclic word of colours allows all of its colour-preserving dihedral
symmetries. Omit colours for identical metals. Descriptor counts concern
the registered coordination frames and omit strand embeddings and dynamics.
"""
import argparse
import json
from math import gcd


def _indexed(k):
    return 5**k + 2**k + 1


def _indexed_fixed_by_mirror(k):
    return 3**k + (-1)**k


def _reflection(k, offset):
    """Counts fixed by i -> offset-i, with and without an additional mirror."""
    half = k // 2
    if k % 2:
        return 8 * 5**half, (4*5**half + 2*2**half) // 3
    if offset % 2:  # two fixed bundles
        value = (8*5**half + 2**half) // 3
        return value, value
    return 24 * 5**(half-1), (2*5**(half-1) + 6 + 4*2**(half-1)) // 3


def counts(k, colors=None):
    if type(k) is not int or k < 3:
        raise ValueError("a cycle needs at least three metals")
    if colors is not None and (len(colors) != k or any(not isinstance(x, str) or not x for x in colors)):
        raise ValueError("give one nonempty achiral colour label per metal")
    # The rotational stabilizer consists of multiples of the least period;
    # when a reflection exists its offsets form a coset of that same subgroup.
    if colors is None:
        period, first_reflection = 1, 0
    else:
        word = tuple(colors)
        period = next(j for j in range(1, k+1) if k % j == 0 and word[j:] + word[:j] == word)
        first_reflection = next((s for s in range(period)
                                 if all(word[i] == word[(s-i) % k] for i in range(period))), None)
    total = fixed = group_size = 0
    for shift in range(0, k, period):
        d = gcd(shift, k)
        total += _indexed(d)
        fixed += _indexed_fixed_by_mirror(d) if (k//d) % 2 else _indexed(d)
        group_size += 1
        if first_reflection is not None:
            a, b = _reflection(k, first_reflection + shift)
            total += a
            fixed += b
            group_size += 1
    total, rem = divmod(total, group_size)
    fixed, rem_fixed = divmod(fixed, group_size)
    if rem or rem_fixed or (total-fixed) % 2:
        raise ArithmeticError("nonintegral orbit count")
    return {"sites": k, "colour_preserving_cycle_symmetries": group_size,
            "indexed_classes": _indexed(k), "indexed_mirror_fixed": _indexed_fixed_by_mirror(k),
            "classes": total, "mirror_fixed": fixed, "enantiomer_pairs": (total-fixed)//2}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("sites", type=int)
    parser.add_argument("--colors", nargs="+", help="achiral site labels in cyclic order")
    args = parser.parse_args()
    try:
        result = counts(args.sites, args.colors)
        print(json.dumps(result))
    except ValueError as exc:
        parser.exit(2, str(exc) + "\n")


if __name__ == "__main__":
    main()
