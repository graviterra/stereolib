"""Three rational multipliers per bend of the rounded beta-cyclodextrin host.

Run without options to emit rows [center,left,right,a,b,c], in zero-based
fixture order. The last three entries are rational strings. Run with
--verify FILE to check every row at the default radius, or set --radius in
angstroms for another check. The same rows can be reused. An unresolved
comparison exits 1 and makes no claim of instability. Malformed input exits 2.
If a diagnostic exceeds Python's decimal conversion limit, its exact
numerator and denominator are reported as hexadecimal strings.

Only proposal uses floating point. Verification reconstructs the arms from
ring_cell_audit.witness(), the rational drawing derived from the pinned
Seidel & Koleva deposition (https://doi.org/10.1107/S160053680904865X).
The radius bounds each independent site displacement in Euclidean norm.
Bond lengths can change. See UniversalBinaryStressRational.lean for the
criterion and physical-cell.md for the quartic.
"""

import argparse
import json
from collections.abc import Sequence
from fractions import Fraction as F
from itertools import combinations
from math import hypot, sqrt
from pathlib import Path
from typing import TypeAlias

if __package__:
    from . import ring_cell_audit as cell
else:
    import ring_cell_audit as cell

DEFAULT_RADIUS = F("0.1127091112")
SCALE = 10**10
Triple: TypeAlias = tuple[F, F, F]
Number: TypeAlias = F | int | str


def rational(x: Number) -> F:
    if type(x) not in (F, int, str):
        raise ValueError("expected an integer, Fraction or rational string")
    try:
        return F(x)
    except (ValueError, ZeroDivisionError) as exc:
        raise ValueError("invalid rational") from exc


def triple(row: Sequence[Number]) -> Triple:
    if not isinstance(row, (list, tuple)) or len(row) != 3:
        raise ValueError("expected a triple")
    return rational(row[0]), rational(row[1]), rational(row[2])


def gram(u: Sequence[Number], v: Sequence[Number]) -> Triple:
    x, y = triple(u), triple(v)
    return cell.dot(x, x), cell.dot(y, y), cell.dot(x, y)


def evaluate(data: Triple, rr: F, factors: Triple) -> tuple[F, F]:
    """Polynomial delta and score from Binary.Stress.verify. rr is squared."""
    xx, yy, xy = data
    a, b, c = factors
    delta = 4 * (a - 1) * b * c - a - b - c
    score = (
        delta * (a + b + c) * rr
        + b * (a + c) * xx
        + c * (a + b) * yy
        + (4 * a - 2) * b * c * xy
    )
    return delta, score


def passes(
    u: Sequence[Number],
    v: Sequence[Number],
    radius: Number,
    multipliers: Sequence[Number],
) -> bool:
    """Check one rational pair of three-dimensional arms at an unsquared radius."""
    r = rational(radius)
    if r < 0:
        raise ValueError("radius must be nonnegative")
    a, b, c = triple(multipliers)
    delta, score = evaluate(gram(u, v), r * r, (a, b, c))
    return a > 1 and b > 0 and c > 0 and delta > 0 and score < 0


def propose(u: Sequence[Number], v: Sequence[Number]) -> Triple:
    """Estimate multipliers at first right angle, with no certification here."""
    x, y, z = gram(u, v)
    if z >= 0:
        raise ValueError("the proposal needs an initially obtuse bend")
    # Common scaling leaves the multipliers unchanged. Form the squared
    # area before conversion to avoid cancellation for nearly opposite rays.
    scale = max(x, y)
    xx, yy, g = float(x / scale), float(y / scale), float(-z / scale)
    h = sqrt(float((x * y - z * z) / (scale * scale)))
    if min(xx, yy, g) <= 0:
        raise ValueError("proposal underflow")
    lo, hi = 1.0, 2.0
    for _ in range(56):
        t = (lo + hi) / 2
        p = 4 * xx * (t - 1) + 2 * h * t * (t * t - 2) + yy * t**3 * (t - 2)
        if p < 0:
            lo = t
        else:
            hi = t
    root = sqrt(4 * xx + 4 * h * t * t + yy * t**4)
    left, right = g * t * t / root, 2 * g / root
    radius = left + right - sqrt(2 * left * right)
    if radius <= 0:
        raise ValueError("proposal underflow")
    first = sqrt(max(0.0, xx - left * left)) + right - radius
    second = sqrt(max(0.0, yy - right * right)) + left - radius

    def approx(length: float) -> F:
        return F(round(SCALE * length / (2 * radius)), SCALE)

    return approx(hypot(first, second)), approx(second), approx(first)


def certify(u: Sequence[Number], v: Sequence[Number], radius: Number) -> Triple | None:
    """Return a checked certificate, or None if this search was inconclusive."""
    r = rational(radius)
    if r < 0:
        raise ValueError("radius must be nonnegative")
    x, y = triple(u), triple(v)
    try:
        a, b, c = propose(x, y)
    except (ValueError, OverflowError):
        return None
    # Opposite arms can have a singular optimal dual. Increasing a makes
    # the determinant positive when 4bc>1. Always recheck the score too.
    for extra in (F(0), F(1, 10**8), F(1, 10**5), F(1, 100)):
        candidate = (a + extra, b, c)
        if passes(x, y, r, candidate):
            return candidate
    return None


def bends():
    payload = cell.witness()
    points = list(map(triple, payload["sites"]))
    adj = [set() for _ in points]
    for i, j in payload["edges"]:
        adj[i].add(j)
        adj[j].add(i)
    for i, row in enumerate(adj):
        for j, k in combinations(sorted(row), 2):
            yield [i, j, k], cell.ray(points, i, j), cell.ray(points, i, k)


def generate() -> list:
    rows = []
    for bend, u, v in bends():
        factors = certify(u, v, DEFAULT_RADIUS)
        if factors is None:
            raise ValueError(f"no certificate found for {bend}")
        rows.append([*bend, *map(str, factors)])
    return rows


def diagnostic(value: F) -> str | dict[str, str]:
    """Keep the exact verdict even when Python declines a decimal conversion."""
    try:
        return str(value)
    except ValueError:
        return {
            "numerator_hex": hex(value.numerator),
            "denominator_hex": hex(value.denominator),
        }


def replay(rows: list, radius: Number = DEFAULT_RADIUS) -> dict:
    """Check the complete ordered list. Read no claimed coordinates or scores."""
    r = rational(radius)
    if r < 0:
        raise ValueError("radius must be nonnegative")
    if not isinstance(rows, list) or len(rows) != 126:
        raise ValueError("expected all 126 host bends")
    failed = []
    deltas = []
    scores = []
    for row, (bend, u, v) in zip(rows, bends(), strict=True):
        if (
            not isinstance(row, list)
            or len(row) != 6
            or any(type(x) is not int for x in row[:3])
            or row[:3] != bend
            or any(not isinstance(x, str) for x in row[3:])
        ):
            raise ValueError(f"expected indices {bend} and three rational strings")
        factors = triple(row[3:])
        if not passes(u, v, r, factors):
            failed.append(bend)
        delta, score = evaluate(gram(u, v), r * r, factors)
        deltas.append(delta)
        scores.append(score)
    return {
        "status": "unresolved" if failed else "verified",
        "cif_sha256": cell.DIGEST,
        "radius_angstrom": diagnostic(r),
        "count": len(rows),
        "verified": len(rows) - len(failed),
        "unresolved": failed,
        "minimum_delta": diagnostic(min(deltas)),
        "largest_score": diagnostic(max(scores)),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", type=Path, metavar="FILE")
    parser.add_argument("--radius", metavar="R")
    args = parser.parse_args()
    try:
        if args.verify is None:
            if args.radius is not None:
                parser.error("--radius requires --verify")
            print(json.dumps(generate()))
            return
        rows = json.loads(args.verify.read_text())
        r = DEFAULT_RADIUS if args.radius is None else rational(args.radius)
        result = replay(rows, r)
        print(json.dumps(result, indent=2))
        if result["unresolved"]:
            raise SystemExit(1)
    except (ValueError, OSError, OverflowError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
