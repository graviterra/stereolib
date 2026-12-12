"""Minimize registered triene coordinates for all positive rise queries on a given menu.

Shoulder j (1..6) rises when z(C2j) > z(C(2j-1)). A query requires a
rise at every listed shoulder in the same pose. Unlisted shoulders are free.
Answers are complete registered E/Z words. Each subrecord uses actual poses
from the 20-pose archive. No membership flag is stored on the molecule.
"""

import argparse
import csv
import io
from collections import Counter
from itertools import combinations
from pathlib import Path

from check_triene_coordinate_record import decode, encode, signs, source_coordinates
from rdkit import rdBase

WORDS = ("ZZZ", "EEZ", "EZE", "ZEE")
SIX = (1 << 6) - 1
REPORT = "minimum-records.tsv"


def rise_mask(points: tuple) -> int:
    return sum(1 << j for j, step in enumerate(signs(points)) if step > 0)


def submasks(menu: int) -> list[int]:
    return [q for q in range(SIX + 1) if q & menu == q]


def shoulders(mask: int) -> str:
    return ",".join(str(j + 1) for j in range(6) if mask & (1 << j)) or "none"


def minimum(full: dict, menu: int) -> tuple[list, tuple[int, ...]]:
    selected = []
    counts = []
    for word in WORDS:
        # For duplicate projected signatures choose the lowest full rise mask.
        poses = sorted(
            (rise_mask(points), points) for points, w in full.items() if w == word
        )
        representative = {}
        for mask, points in poses:
            representative.setdefault(menu & mask, points)
        maximal = [
            a
            for a in representative
            if not any(a != b and a & b == a for b in representative)
        ]
        chosen = [representative[a] for a in maximal]
        # The conjunction demanding all rises in a maximal signature can be
        # witnessed only by a pose with exactly that projected signature.
        for request in maximal:
            assert {mask & menu for mask, _ in poses if mask & request == request} == {
                request
            }

        # Independently minimize over all subsets of the actual poses (at
        # most eight per word). The bitset records all answered conjunctions.
        coverage = [
            sum(1 << q for q in submasks(menu) if mask & q == q) for mask, _ in poses
        ]
        target = union(coverage)
        least = next(
            k
            for k in range(1, len(poses) + 1)
            if any(union(subset) == target for subset in combinations(coverage, k))
        )
        assert len(chosen) == least
        selected.extend(chosen)
        counts.append(least)
    return selected, tuple(counts)


def union(bitsets) -> int:
    result = 0
    for item in bitsets:
        result |= item
    return result


def direct_answer(record: dict, required: int) -> set[str]:
    # Read the registered z coordinates directly, independent of the
    # signature-based selection and independent of any source pose index.
    return {
        word
        for points, word in record.items()
        if all(
            points[2 * j + 1][2] > points[2 * j][2]
            for j in range(6)
            if required & (1 << j)
        )
    }


def replay(write: Path | None, read: Path | None) -> None:
    source = source_coordinates()
    full = decode(encode(source))
    assert len(full) == len(source) == 20
    assert Counter(full.values()) == {"ZZZ": 8, "EEZ": 4, "EZE": 4, "ZEE": 4}
    assert {rise_mask(points) for points in full} == {
        m for m in range(64) if m.bit_count() == 3
    }
    expected = [direct_answer(full, q) for q in range(64)]
    if write:
        write.mkdir(parents=True, exist_ok=True)

    summary = io.StringIO()
    table = csv.writer(summary, delimiter="\t", lineterminator="\n")
    table.writerow(
        (
            "rising_shoulders_available",
            "minimum_poses",
            *WORDS,
            "allowed_conjunctions",
            "coordinate_record",
        )
    )
    totals = {}
    checks = 0
    for menu in range(64):
        selected, counts = minimum(full, menu)
        filename = f"menu-{menu:02d}.json"
        payload = encode(selected)
        if write:
            path = write / filename
            path.write_text(payload, encoding="utf-8")
            payload = path.read_text(encoding="utf-8")
        if read:
            payload = (read / filename).read_text(encoding="utf-8")
        observed = decode(payload)
        assert observed == {p: full[p] for p in selected}, filename
        for q in submasks(menu):
            assert direct_answer(observed, q) == expected[q], (menu, q)
            checks += 1
        totals[menu] = len(observed)
        table.writerow(
            (shoulders(menu), len(observed), *counts, len(submasks(menu)), filename)
        )
        if menu == 0b010101:  # one endpoint at each alkene, shoulders 1, 3, 5
            assert counts == (1, 2, 2, 2)
            # The sole maximal ZZZ signature requires those three rises; the
            # unmeasured opposite shoulder 2 therefore falls in its retained pose.
            assert "ZZZ" in expected[0b000010] - direct_answer(observed, 0b000010)
    assert checks == 3**6
    for menu, total in totals.items():
        k = menu.bit_count()
        if k == 2:
            assert total == (6 if menu in (3, 12, 48) else 5)
        else:
            assert total == {0: 4, 1: 4, 3: 7, 4: 10, 5: 14, 6: 20}[k]
    if write:
        (write / REPORT).write_text(summary.getvalue(), encoding="utf-8")
    if read:
        assert (read / REPORT).read_text(encoding="utf-8") == summary.getvalue()
    print(
        f"RDKit {rdBase.rdkitVersion}: 64 minimum coordinate records, {checks} positive "
        "conjunction readbacks, exhaustive per-word minima and widening control passed."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument(
        "--write",
        type=Path,
        metavar="DIR",
        help="write and reread every minimum record",
    )
    mode.add_argument(
        "--read",
        type=Path,
        metavar="DIR",
        help="replay a saved set of records and its TSV",
    )
    args = parser.parse_args()
    replay(args.write, args.read)
