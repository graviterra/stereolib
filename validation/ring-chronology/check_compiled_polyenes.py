"""Compile an indexed E/Z support into a synthetic 12n-carbon coreCIF.

Example:
  python check_compiled_polyenes.py --output even.cif ZZZ ZEE EZE EEZ

The model has ten methylenes per spacer and two flanks per alkene. It
minimizes the largest assembly, with no promise of uniform probabilities.
The search is exponential. Use small explicit supports. With --export or
--read-dir, check every nonempty support on three C=C sites plus selected
seven- and nine-site cases. Requires RDKit and Gemmi.
"""

import argparse
import sys
from collections import Counter
from itertools import product
from pathlib import Path

import gemmi
from check_independent_arm_cif import cif, target, verify_geometry
from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_assembly import solve


def verify(block, words, entries):
    n = len(entries) // 2
    actual, _ = verify_geometry(block, n, entries)
    assert set(actual) == set(words)
    return actual


def compile_record(path, words, write):
    entries = solve(words)
    n = len(entries) // 2
    if n < 2:
        raise ValueError(
            "The molecular construction requires at least two alkene sites."
        )
    if write:
        contents = cif(n, "compiled", entries)
        verify(gemmi.cif.read_string(contents).sole_block(), words, entries)
        path.write_text(contents, encoding="ascii")
    counts = verify(gemmi.cif.read_file(str(path)).sole_block(), words, entries)
    return max(len(s) for _, s in entries), counts


def examples():
    all_words = ["".join(w) for w in product("ZE", repeat=3)]
    for i in range(1, 256):
        yield f"triene-{i:03d}", [w for k, w in enumerate(all_words) if i >> k & 1]
    for n, name in ((7, "simplex"), (7, "single"), (9, "grid")):
        yield name, sorted(target(n, name))


def check_corruptions():
    words = ["ZZZ", "ZEE", "EZE", "EEZ"]
    entries = solve(words)
    text = cif(3, "negative", entries)
    row = next(line for line in text.splitlines() if line.startswith("C1 C "))
    fields = row.split()
    extra = "\n".join(
        " ".join([f"C1G{i}", *fields[1:6], "0.2", "Extra", str(i)]) for i in range(1, 6)
    )
    fields[3] = "0.99"
    for replacement, reason in (
        (" ".join(fields), "wrong arm coordinates"),
        (extra, "variable joining or vinyl site"),
    ):
        altered = gemmi.cif.read_string(text.replace(row, replacement)).sole_block()
        try:
            verify(altered, words, entries)
        except AssertionError as error:
            assert str(error) == reason, str(error)
        else:
            raise AssertionError("Invalid joining carbon accepted")


def replay(folder, write):
    check_corruptions()
    if write:
        folder.mkdir(exist_ok=True, parents=True)
    summary = ["file\tmin_max_settings\tposes\twords\tmultiplicities"]
    histogram = Counter()
    for name, words in examples():
        path = folder / (name + ".cif")
        cap, counts = compile_record(path, words, write)
        if len(words[0]) == 3:
            histogram[cap] += 1
        else:
            assert cap == {"simplex": 4, "single": 8, "grid": 3}[name]
        fields = [
            path.name,
            str(cap),
            str(counts.total()),
            ",".join(words),
            ",".join(str(counts[w]) for w in words),
        ]
        summary.append("\t".join(fields))
    data = "\n".join(summary) + "\n"
    if write:
        (folder / "records.tsv").write_text(data)
    else:
        assert (folder / "records.tsv").read_text() == data
    print(
        "Triene minimum largest assembly size and number of supports:",
        sorted(histogram.items()),
    )
    print("All 255 triene supports and three larger controls read back exactly.")
    print(f"Gemmi {gemmi.__version__}, RDKit {rdBase.rdkitVersion}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to verify the records.")
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--export", type=Path)
    mode.add_argument("--read-dir", type=Path)
    mode.add_argument("--output", type=Path)
    parser.add_argument("words", nargs="*")
    args = parser.parse_args()
    if args.output:
        if args.output.exists():
            parser.error("Choose a new output file.")
        try:
            cap, counts = compile_record(args.output, args.words, True)
        except ValueError as error:
            parser.error(str(error))
        print("Minimum largest assembly size", cap)
        print("Indexed words and pose counts", dict(counts))
    elif args.words:
        parser.error("Supply --output with explicit words")
    else:
        replay(args.export or args.read_dir, bool(args.export))
