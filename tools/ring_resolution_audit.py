"""Resolve the exact endpoint readings of the eight saved 12-mer frameworks.

Run with no arguments or supply the JSON output of ring_local_audit.py with
--local-report. Each word chooses reflections in reported cut order, first
cut in bit zero. Compute terminal coordinates over the rationals and compare
the ordered squared distance residues to the separate modular certificate.

The gaps concern ordinary lengths in angstroms at fixed, exact three-hop data.
Rounding is componentwise to nearest with positive ties rounded upward.
These are codeword separations, without any coordinate uncertainty model.
"""

import argparse
import json
from collections.abc import Iterator
from hashlib import sha256
from itertools import pairwise
from math import isqrt
from pathlib import Path
from typing import Any, TypeAlias

if __package__:
    from . import ring_local_audit as local
else:
    import ring_local_audit as local

Point: TypeAlias = tuple[int, int, int]
Vector: TypeAlias = tuple[int, ...]
Pair: TypeAlias = tuple[int, int]
Report: TypeAlias = dict[str, object]

# The stored glucan coordinates are integer multiples of 10^-4 angstrom.
SOURCE_SCALE = 10**4
TICKS = 10**12
STEPS = ("0.0001", "0.001", "0.01", "0.1", "1")


def images(
    xyz: list[Point], cuts: list[local.Hinge], reps: set[int]
) -> tuple[dict[int, list[Point]], int]:
    """Append the reflected half of each orbit with a common denominator."""
    states = {i: [xyz[i]] for i in reps}
    den = 1
    for cut in cuts:
        o = xyz[cut.face[0]]
        a, b, c = local.minus(xyz[cut.face[1]], o)
        x, y, z = local.minus(xyz[cut.face[2]], o)
        u, v, w = b * z - c * y, c * x - a * z, a * y - b * x
        g = u * u + v * v + w * w
        if not g:
            raise ValueError("degenerate cut")
        for i, row in states.items():
            retained = [(r * g, s * g, t * g) for r, s, t in row]
            if i not in cut.moving:
                states[i] = retained + retained
                continue
            other = []
            for r, s, t in row:
                h = 2 * (
                    (r - den * o[0]) * u + (s - den * o[1]) * v + (t - den * o[2]) * w
                )
                other.append((r * g - h * u, s * g - h * v, t * g - h * w))
            states[i] = retained + other
        den *= g
    return states, den


def numerators(
    xyz: list[Point], cuts: list[local.Hinge], queries: list[Pair]
) -> tuple[list[Vector], int]:
    states, den = images(xyz, cuts, {i for pair in queries for i in pair})

    def norm2(a: Point, b: Point) -> int:
        return (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2 + (a[2] - b[2]) ** 2

    return [
        tuple(norm2(states[i][word], states[j][word]) for i, j in queries)
        for word in range(2 ** len(cuts))
    ], den


def modular_digest(rows: list[Vector], den: int, modulus: int) -> str:
    inv = pow(den * den, -1, modulus)
    residues = [[x * inv % modulus for x in row] for row in rows]
    return sha256(json.dumps(residues, separators=(",", ":")).encode()).hexdigest()


def compare_gaps(x: Pair, y: Pair) -> int:
    """Compare |sqrt(a)-sqrt(b)| and |sqrt(c)-sqrt(d)| exactly."""
    a, b = x
    c, d = y
    t = a + b - c - d
    if t < 0:
        return -compare_gaps(y, x)
    # Compare t + 2*sqrt(c*d) with 2*sqrt(a*b), both nonnegative.
    # Squaring amounts to comparing 4*t*sqrt(c*d) with z.
    z = 4 * (a * b - c * d) - t * t
    if z < 0:
        return 1
    diff = 16 * t * t * c * d - z * z
    return (diff > 0) - (diff < 0)


def dominant(a: Vector, b: Vector) -> Pair:
    """One coordinate pair attaining the vector's maximum absolute difference."""
    p = a[0], b[0]
    for x, y in zip(a[1:], b[1:], strict=True):
        if compare_gaps((x, y), p) > 0:
            p = x, y
    return p


def neighbors(ticks: list[Vector], from_zero: bool) -> Iterator[Pair]:
    """Narrow the search by first-coordinate differences in integer ticks."""
    if from_zero:
        for j in range(1, len(ticks)):
            yield 0, j
        return
    order = sorted(range(len(ticks)), key=lambda i: ticks[i])

    def distance(i: int, j: int) -> int:
        return max(abs(x - y) for x, y in zip(ticks[i], ticks[j], strict=True))

    best = min(distance(i, j) for i, j in pairwise(order))
    # An integer tick gap differs from the exact scaled gap by less than
    # one. A gap >= best+2 cannot beat an observed integer gap of best.
    for k, i in enumerate(order):
        for h in range(k + 1, len(order)):
            j = order[h]
            if ticks[j][0] - ticks[i][0] > best + 1:
                break
            gap = distance(i, j)
            if gap <= best + 1:
                best = min(best, gap)
                yield min(i, j), max(i, j)


def minimum(rows: list[Vector], ticks: list[Vector], from_zero: bool) -> Report:
    best: Pair | None = None
    words = (0, 1)
    for i, j in neighbors(ticks, from_zero):
        gap = dominant(rows[i], rows[j])
        cmp = -1 if best is None else compare_gaps(gap, best)
        if cmp < 0 or (cmp == 0 and (i, j) < words):
            words = i, j
            best = gap
    i, j = words
    delta = max(abs(x - y) for x, y in zip(ticks[i], ticks[j], strict=True))
    return {"words": words, "lower_ticks": max(0, delta - 1), "upper_ticks": delta + 1}


def rounded_counts(ticks: list[Vector]) -> dict[str, int]:
    # Every half step lies on an integer tick, so flooring each exact
    # length to this grid preserves its half-up rounded bin exactly.
    return {
        step: len({tuple((x + size // 2) // size for x in row) for row in ticks})
        for k, step in enumerate(STEPS)
        for size in [TICKS * 10**k // SOURCE_SCALE]
    }


def audit(path: Path, reference: dict[str, Any]) -> Report:
    raw = path.read_bytes()
    if reference["file"] != path.name or reference["sha256"] != sha256(raw).hexdigest():
        raise ValueError("fixture name or digest mismatch")
    xyz, bonds = local.parse(raw)
    graph: local.Graph = [set() for _ in xyz]
    for i, j in bonds:
        graph[i].add(j)
        graph[j].add(i)
    hop, _, _ = local.hops(graph)
    _, cuts = local.hinges(graph, hop)
    cert = reference["three_hop_certificate"]
    if len(cuts) > 15 or [list(cut.face) for cut in cuts] != [
        list(f) for f in cert["cut_faces"]
    ]:
        raise ValueError("unexpected cut count or order")
    query = reference["unrestricted_after_three_hops"]
    pairs = [(i, j) for i, j in query["pairs"]]
    if (
        not pairs
        or len(pairs) > len(cuts)
        or any(
            type(i) is not int
            or type(j) is not int
            or i == j
            or not (0 <= i < len(xyz) and 0 <= j < len(xyz))
            for i, j in pairs
        )
    ):
        raise ValueError("invalid endpoint pairs")
    rows, den = numerators(xyz, cuts, pairs)
    if len(rows) != cert["tables"] or len(set(rows)) != len(rows):
        raise ValueError("required one distinct reading vector per word")
    digest = modular_digest(rows, den, cert["modulus"])
    if digest != query["word_ordered_residues_sha256"]:
        raise ValueError("modular and rational endpoint results differ")
    scale = (TICKS // SOURCE_SCALE) ** 2
    floors = {x: isqrt(x * scale) // den for row in rows for x in row}
    ticks = [tuple(floors[x] for x in row) for row in rows]
    return {
        "file": path.name,
        "sha256": reference["sha256"],
        "pairs": pairs,
        "words": len(rows),
        "matching_residue_sha256": digest,
        "minimum_infinity_gap": minimum(rows, ticks, False),
        "minimum_from_word_zero": minimum(rows, ticks, True),
        "distinct_vectors_after_rounding_angstrom": rounded_counts(ticks),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--local-report", type=Path, help="previous ring_local_audit.py JSON"
    )
    args = parser.parse_args()
    try:
        saved = None
        if args.local_report is not None:
            saved = {r["file"]: r for r in json.loads(args.local_report.read_bytes())}
        results = []
        for name in local.DEFAULTS[:8]:
            path = local.STRUCTURES / f"{name}-input.json"
            results.append(
                audit(path, local.audit(path) if saved is None else saved[path.name])
            )
    except (KeyError, TypeError, ValueError, OSError) as exc:
        parser.error(str(exc))
    print(json.dumps({"ticks_per_angstrom": TICKS, "frameworks": results}, indent=2))


if __name__ == "__main__":
    main()
