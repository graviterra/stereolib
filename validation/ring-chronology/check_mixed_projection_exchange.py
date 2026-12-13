"""Finite cross-check of mixed R/S, E/Z and M/P projection records.

Run with python-flint 0.9.0. Test the reader on the drawing alone, then
rename all carbon indices, reverse bonds and change the order of records.
The expected tables concern candidate signings, not experimental molecules.
"""
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from mixed_ring_geometry import render
from mixed_ring_layout import design
from mixed_ring_projection import report


def relabel(drawing, rng):
    ids = list(range(len(drawing["xy"])))
    rng.shuffle(ids)
    points = [None] * len(ids)
    for i, point in enumerate(drawing["xy"]):
        points[ids[i]] = point
    bonds = [[ids[j], ids[i], order] for i, j, order in drawing["bonds"]]
    rng.shuffle(bonds)
    return dict(drawing, xy=points, bonds=bonds)


def compare(centres, cores, words, rng):
    problem = {"centres": centres, "cores": cores, "words": words}
    drawing = render(*design(problem)).drawing
    assert set(drawing) == {"xy", "bonds", "units_per_angstrom", "error"}
    for data in (drawing, relabel(drawing, rng)):
        observed = report(data)["candidate_sign_counts"]
        assert observed == dict(Counter(words)), (problem, observed)
    return len(drawing["xy"])


def main():
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    rng = Random(621)
    # There are four pairs under simultaneous R/S and M/P reversal.
    pairs = [("R" + ez + mp, "S" + ez + ("P" if mp == "M" else "M"))
             for ez, mp in product("ZE", "MP")]
    for mask in range(16):
        words = [w for i, pair in enumerate(pairs) if mask & (1 << i) for w in pair]
        compare(1, [1, 2], words, rng)
    compare(1, [1, 2], [*pairs[0], *pairs[0], *pairs[2]], rng)
    size = compare(2, [1, 2, 3, 4], ["RSZMEP", "SRZPEM", "RREPEM", "SSEMEP"], rng)
    print(f"16 mirror-closed sets, repeated pair and {size}-carbon example passed twice")


if __name__ == "__main__":
    main()
