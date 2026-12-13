"""Enumerate two signed difference models and the seven-site two-sign model."""

import json
import sys
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from affine_ring_closure import simplex


def differences(weights):
    """Direct search over all ternary differences (s - t)/2."""
    return {
        "".join("Z" if x == 0 else "E" for x in row)
        for row in product((-1, 0, 1), repeat=len(weights))
        if sum(a * x for a, x in zip(weights, row, strict=True)) == 0
    }


def both(coeffs):
    """Direct search over the two independent signs of every site."""
    words = set()
    for row in product((-1, 1), repeat=2 * len(coeffs)):
        pairs = list(zip(row[::2], row[1::2], strict=True))
        if sum(a * s + b * t for (a, b), (s, t) in zip(coeffs, pairs, strict=True)) == 0:
            words.add("".join("Z" if s == t else "E" for s, t in pairs))
    return words


def target(labels):
    return {
        "".join("ZE"[(u & x).bit_count() % 2] for x in labels)
        for u in range(8)
    }


def mask(word):
    return sum(1 << i for i, letter in enumerate(word) if letter == "E")


def run():
    labels = list(range(1, 8))
    w7 = [1, 5, 6, 25, 26, 30, 31]
    w11 = [-19500, 16246, 3224, -12521, 1, 5, 25, 125, 625, 3125, 15625]
    seven = differences(w7)
    eleven = differences(w11)
    desired = target(labels)
    repeated = target(labels + [2, 3, 6, 7])
    assert len(desired) == len(repeated) == 8
    assert both(simplex(3)) == desired
    masks = {mask(word) for word in desired}
    assert {mask(word) for word in seven} == (masks | {127 - m for m in masks}) - {52}
    assert repeated < eleven
    assert {mask(word) for word in eleven - repeated} == {103, 724, 842, 1196, 1330, 1921}
    assert len(seven) == 15 and "EEEZZZZ" in seven - desired
    assert len(eleven) == 14
    return {
        "seven": {
            "weights": w7,
            "both_signs": simplex(3),
            "target": sorted(desired),
            "additional": sorted(seven - desired),
        },
        "eleven": {
            "weights": w11,
            "target": sorted(repeated),
            "additional": sorted(eleven - repeated),
        },
    }


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    print(json.dumps(run(), indent=2))
