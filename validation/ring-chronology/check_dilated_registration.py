"""Measure how far complete local observations can agree on two different polyenes.

Uniformly insert k-1 ordinary Z motifs after each motif of the four-feature
C48 registration pair. A window is an ordered tuple of consecutive motifs.
Count it at all possible starts, both clockwise and counterclockwise. All
windows through width k agree and a window of width k+1 separates the pair.
--export DIR saves the count summary, native identifiers and the expanded SDFs.
"""
import argparse
import csv
from collections import Counter
from itertools import combinations
from pathlib import Path

from check_twelve_site_registration import (
    CHANNELS,
    actions,
    landmark_distance,
    pattern,
    read_channels,
    verify,
)
from rdkit import Chem, rdBase
from rdkit.Chem import rdinchi, rdMolDescriptors

ORDINARY = (False, False, False, False)
AC = (True, False, True, False)
BD = (False, True, False, True)


def dilate(rows, k):
    return tuple(x for row in rows for x in (row,) + (ORDINARY,) * (k - 1))


def histogram(rows, width):
    n = len(rows)
    return Counter(
        tuple(rows[(i + direction*j) % n] for j in range(width))
        for i in range(n) for direction in (-1, 1)
    )


def check_windows(left, right, k):
    n = len(left)
    assert n == len(right) == 12*k
    assert (landmark_distance(left), landmark_distance(right)) == (k, 5*k)
    symbols = Counter(left)
    assert Counter(right) == symbols
    for width in range(1, k+1):
        # Each nonordinary motif can occur at each one of the width offsets
        # in two directions. Every other entry in such a window is ordinary.
        expected = Counter()
        for symbol, count in symbols.items():
            if symbol != ORDINARY:
                for offset in range(width):
                    word = (ORDINARY,) * offset + (symbol,) + (ORDINARY,) * (width-1-offset)
                    expected[word] = 2*count
        expected[(ORDINARY,)*width] = 2*n - expected.total()
        assert histogram(left, width) == expected == histogram(right, width)
    word = (AC,) + (ORDINARY,) * (k-1) + (BD,)
    a, b = histogram(left, k+1), histogram(right, k+1)
    assert (a[word], b[word]) == (1, 0)
    assert a.total() == b.total() == 24*k
    assert (a - b).total() == (b - a).total() == 18


def check_projections(k, native):
    results = []
    blocks = []
    for width in range(5):
        for names in combinations(CHANNELS, width):
            keep = "".join(names)
            x, y = (pattern(target, keep) for target in (False, True))
            left, right = dilate(x, k), dilate(y, k)
            maps = actions(left, right)
            assert bool(maps) == (width < 4)
            if keep:
                # Pick any retained mark: its image is another original
                # motif, so the shift must be divisible by k. Conversely a
                # lifted original registration maps all intervening zeros.
                assert maps == {(s, k*t) for s, t in actions(x, y)}
            else:
                assert len(maps) == 24*k
            if width == 4:
                check_windows(left, right, k)
            if native:
                records = [verify(rows, keep) for rows in (left, right)]
                ids = [v for v, _ in records]
                assert (ids[0] == ids[1]) == bool(maps)
                if width == 4:
                    blocks = [block for _, block in records]
                    for pair in (
                        [rdinchi.InchiToMol(v)[0] for v in ids],
                        [Chem.MolFromMolBlock(block, removeHs=False) for block in blocks],
                    ):
                        rows = [read_channels(mol, True, len(left)) for mol in pair]
                        check_windows(*rows, k)
                        formula = f"C{48*k-14}[13C]14H{72*k-6}D6"
                        assert all(rdMolDescriptors.CalcMolFormula(
                            mol, separateIsotopes=True) == formula for mol in pair)
                results.append((k, keep or "-", len(maps), *ids))
    return results, blocks


def write_tsv(path, header, rows):
    with path.open("w", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    args = parser.parse_args()
    if not __debug__:
        parser.error("enable assertions")
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    ids, stats = [], []
    for k in range(1, 25):
        native = k <= 3
        records, blocks = check_projections(k, native)
        ids.extend(records)
        stats.append((k, 12*k, 48*k, k+1, k, 5*k, int(native)))
        if args.export and blocks and k > 1:
            for label, block in zip(("source", "target"), blocks, strict=True):
                (args.export / f"k{k}-{label}.sdf").write_text(block)
    if args.export:
        write_tsv(args.export / "window-widths.tsv",
                  ("dilation", "sites", "carbons", "first_distinct_window",
                   "source_landmark_distance", "target_landmark_distance", "native_replay"), stats)
        write_tsv(args.export / "identifiers.tsv",
                  ("dilation", "channels", "registrations", "source_standard_inchi",
                   "target_standard_inchi"), ids)
    print(f"RDKit {rdBase.rdkitVersion}, InChI {rdinchi.GetInchiVersion()}")
    print("Dilation 1..24: equal window counts through k, first difference at k+1, "
          "landmark distances k and 5k; all sixteen channel subsets checked at each size.")
    print("C48, C96, C144: all 48 projected pairs round-tripped. Full-pair distances "
          "and window histograms verified on both InChI and V3000 reconstruction.")


if __name__ == "__main__":
    main()
