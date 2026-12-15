"""Check open and closed optimum radii in the one-length ring design.

At k=1 the exact Z-only interval ends at 1+2√2, or 5 for target 4.
Test both endpoints, the optimal center and perturbations on either side.
Validate the emitted geometry at each length, including wrong-letter requests.
"""

from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from check_ring_angle_circuit import decode, holds
from check_ring_design_length import check_edges
from check_ring_design_radical import EPS, ROOT, Q, candidate
from ring_design_tolerance import example

Requests = dict[tuple[bool, str | None], dict]
LOWER = ["dot", "X4", "O", "A", {"lower": "0"}]


def score_test(k: int, open_right: bool) -> list:
    """The last arithmetic gate precedes the auxiliary length encoding."""
    band = {"lower": "0"} if open_right else {"lower": "0", "openLeft": True}
    return ["dot", f"X{2 * k + 8}", "O", "A", band]


def symbolic(k: int, target: int) -> Requests:
    """Opening the interval changes one row. A fixed letter adds one row."""
    requests = {
        (opened, letter): example(k, letter, target=target, open_right=opened)
        for opened, letter in product((False, True), (None, "E", "Z"))
    }
    base = requests[False, None]
    rows = base["constraints"]
    counts = Counter(row[0] for row in rows)
    if len(base["sites"]) != 212 + 16 * k or counts != Counter(
        dot=629 + 48 * k, nonbond=196 + 16 * k, bond=10, bend=2, hand=1
    ):
        raise AssertionError(("unexpected scene size", k, counts))
    if rows.count(LOWER) != 1 or rows.count(score_test(k, False)) != 1:
        raise AssertionError("missing length or score test")
    ring = base["readouts"][0]["ring"]
    for (opened, letter), scene in requests.items():
        if "lift" in scene or any(
            scene[key] != base[key] for key in ("sites", "parameters", "readouts")
        ):
            raise AssertionError("symbolic scene depends on a candidate")
        expected = rows.copy()
        expected[rows.index(score_test(k, False))] = score_test(k, opened)
        actual = scene["constraints"].copy()
        if letter:
            actual.remove(["alkene", *ring[:4], letter])
        if actual != expected:
            raise AssertionError("wrong endpoint or letter syntax")
    return requests


def check(
    requests: Requests, k: int, target: int, r: F | Q, sign: int, pose: dict
) -> None:
    """Compare all geometric failures with the independently evaluated score."""
    base = requests[False, None]
    symbol = check_edges(base, pose, r)
    if symbol != ("Z" if sign > 0 else "E"):
        raise AssertionError("wrong endocyclic reading")
    value = r - 1
    for _ in range(k):
        value = value**2
    score = value + sign * target * 2 ** (2**k)
    for label, expected in (("X0", r), ("X4", r - 1), (score_test(k, False)[1], score)):
        (x, y, _), _ = pose[label]
        if x / y != expected:
            raise AssertionError(("wrong decoded signal", label, r))
    for (opened, letter), scene in requests.items():
        failed = [row for row in scene["constraints"] if not holds(pose, row)]
        required = []
        if r < 1:
            required.append(LOWER)
        if score < 0 or (score == 0 and not opened):
            required.append(score_test(k, opened))
        if letter and letter != symbol:
            ring = scene["readouts"][0]["ring"]
            required.append(["alkene", *ring[:4], letter])
        if failed != required:
            raise AssertionError((k, target, r, sign, opened, letter, failed, required))
        if k == 1 and letter is None:
            upper = 1 + 2 * ROOT if target == 2 else F(5)
            e_available = r >= upper if opened else r > upper
            available = r >= 1 and (symbol == "Z" or e_available)
            if available == bool(failed):
                raise AssertionError(
                    ("interval disagrees with rows", r, opened, symbol)
                )


def replay(k: int, target: int, lengths: list[F | Q]) -> int:
    """Use direct rational lifts or interpolate directions for a radical."""
    requests = symbolic(k, target)
    base = requests[False, None]
    for sign in (-1, 1):
        samples = {}
        for r in lengths:
            if isinstance(r, Q):
                if not samples:
                    samples = {
                        i: example(k, None, F(i), sign, target)["lift"]
                        for i in range(1, 2**k + 2)
                    }
                pose = candidate(base, samples, r)
            else:
                result = example(k, None, r, sign, target)
                pose = decode(base, result.pop("lift"))
                if result != base:
                    raise AssertionError("candidate changed the symbolic design")
            check(requests, k, target, r, sign, pose)
    return 2 * len(requests) * len(lengths)


def main() -> None:
    symbolic(64, 2)  # This would be infeasible if compilation evaluated 2^(2^k).
    count = 0
    for target, radius in ((2, ROOT), (4, F(2))):
        center = 1 + radius
        lo, hi = center - radius, center + radius
        if lo != 1 or (hi - 1) ** 2 != 4 * target:
            raise AssertionError("wrong proposed box")
        count += replay(
            1, target, [lo - EPS, lo, lo + EPS, center, hi - EPS, hi, hi + EPS]
        )
    count += replay(3, 2, [F("3.18"), F("3.19")])
    count += replay(8, 2, [F(3), F(4)])
    print(f"Exact design tolerance replay passed for {count} geometric checks.")


if __name__ == "__main__":
    main()
