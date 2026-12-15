"""Exact rational certificate for one local K3,3 packing minimum.

See docs/papers/ring-motion-manuscript/packing/local.md for the proof.
Only the trial coordinates in the archived JSON are used. The active root
is a different placement from the strict drawing in ring_packing_audit.
"""

from __future__ import annotations

import json
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
from typing import NamedTuple

SEED = (
    Path(__file__).resolve().parents[1]
    / "docs/papers/ring-motion-manuscript/packing/k33-all-angles.json"
)
RADIUS = F(1, 10**9)
PINS = frozenset({0, 1, 2, 4, 5, 8})
FREE_SITE = 10
D = 45  # the last variable is twice the common cosine tolerance
Vector = list[F]
Matrix = list[Vector]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def seed(path: Path = SEED) -> Vector:
    """Read the six junctions and nine row-major trial sites, without projection."""
    data = json.loads(path.read_text(encoding="utf-8"))
    scale = data["scale"]
    require(type(scale) is int and scale > 0, "invalid trial scale")
    edges = list(product(range(3), range(3, 6)))
    require([(i, j) for i, j, _ in data["bridges"]] == edges, "wrong graph or order")
    sites = data["junctions"] + [row[2] for row in data["bridges"]]
    require(len(sites) == 15 and all(len(p) == 3 for p in sites), "wrong site count")
    require(
        all(type(k) is int for p in sites for k in p), "integer coordinates required"
    )
    return [F(k, scale) for p in sites for k in p] + [F("0.59652770443428")]


class Row(NamedTuple):
    kind: str
    i: int
    j: int


def constraints() -> tuple[list[Row], list[Row]]:
    """Generate every constraint from the graph and select the proposed contacts."""
    edges = list(product(range(3), range(3, 6)))
    bonds = {(j, k) for k, edge in enumerate(edges, 6) for j in edge}
    bends = set(edges)
    for i in range(6):
        bends.update(combinations(sorted(k for j, k in bonds if i == j), 2))
    nonbonds = set(combinations(range(15), 2)) - bonds
    require((len(bonds), len(bends), len(nonbonds)) == (18, 27, 87), "wrong counts")
    chosen = {Row("upper" if (i == 0) == (j == 3) else "lower", i, j) for i, j in edges}
    chosen.update(
        Row("lower", i, j)
        for i, j in (
            (6, 7),
            (6, 8),
            (9, 11),
            (12, 14),
            (6, 9),
            (6, 12),
            (7, 13),
            (8, 11),
            (8, 14),
        )
    )
    chosen.update({Row("upper", 13, 14), Row("upper", 11, 14), Row("contact", 6, 11)})
    inequalities = {Row(kind, i, j) for kind in ("lower", "upper") for i, j in bends}
    inequalities.update(Row("contact", i, j) for i, j in nonbonds)
    require(len(chosen) == 21 and chosen <= inequalities, "invalid active system")
    require(all(FREE_SITE not in r[1:] for r in chosen), "free bridge is active")
    equations = [Row("bond", i, j) for i, j in sorted(bonds)]
    return equations + sorted(chosen), sorted(inequalities - chosen)


def evaluate(row: Row, x: Vector) -> tuple[F, Vector]:
    """A zero bond residual or nonnegative slack, with its exact gradient."""
    kind, i, j = row
    angular = kind in ("lower", "upper")
    sign = -1 if kind == "upper" else 1
    z = F(0)
    gradient = [F(0)] * (D + 1)
    for k in range(3):
        a, b = 3 * i + k, 3 * j + k
        v = x[a] - x[b]
        z += v * v
        gradient[a], gradient[b] = sign * 2 * v, -sign * 2 * v
    if angular:
        gradient[D] = F(1)
        return sign * (z - F(8, 3)) + x[D], gradient
    return z - 1, gradient


def inverse(matrix: Matrix) -> Matrix:
    """Gauss-Jordan elimination with exact pivots over the rationals."""
    n = len(matrix)
    require(n > 0 and all(len(row) == n for row in matrix), "expected square system")
    a = [row + [F(int(i == j)) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((k for k in range(j, n) if a[k][j]), None)
        if pivot is None:
            raise ValueError("singular Jacobian")
        a[j], a[pivot] = a[pivot], a[j]
        scale = a[j][j]
        a[j] = [v / scale for v in a[j]]
        for k, row in enumerate(a):
            if k != j and row[j]:
                a[k] = [v - row[j] * b for v, b in zip(row, a[j], strict=True)]
    return [row[n:] for row in a]


def row_norm(row: Vector) -> F:
    return sum(map(abs, row), F(0))


def solve_box(x: Vector, rows: list[Row], *, core: bool) -> tuple[Matrix, Vector, F, F]:
    pins = PINS | {3 * FREE_SITE + i for i in range(3 if core else 1)}
    cols = [k for k in range(D + 1) if k not in pins]
    require(len(rows) == len(cols), "wrong dimension")
    values, jac = zip(*(evaluate(row, x) for row in rows), strict=True)
    inv = inverse([[g[k] for k in cols] for g in jac])
    norm = max(map(row_norm, inv))
    q = 24 * RADIUS * norm
    require(q < 1, "contraction fails")
    step = [sum(a * b for a, b in zip(row, values, strict=True)) for row in inv]
    return inv, step, norm, q


def pins_regular(x: Vector) -> None:
    """Two coordinate differences and their projected area fix local rotations."""
    a, b = x[3] - x[0], x[4] - x[1]
    c, d = x[6] - x[0], x[7] - x[1]
    e = 2 * RADIUS
    require(abs(a) > e, "axis pin")
    require(
        abs(a * d - b * c) > e * (abs(a) + abs(b) + abs(c) + abs(d)) + 2 * e * e,
        "area pin",
    )


def certify(x: Vector) -> dict[str, str | int]:
    require(
        len(x) == D + 1 and all(isinstance(v, F) for v in x), "exact fractions required"
    )
    pins_regular(x)
    active, inactive = constraints()
    # All neglected inequalities stay strictly feasible in the whole box.
    margins = []
    for row in inactive:
        slack, gradient = evaluate(row, x)
        margins.append(slack - RADIUS * row_norm(gradient) - 12 * RADIUS**2)
    require(min(margins) > F("0.16"), "inactive inequality fails")
    require(F(1, 3) + RADIUS < x[D] < F(4, 3) - RADIUS, "invalid bend range")
    # The span through M11 is upper-active, so 3 < z < 4.
    require(Row("upper", 1, 4) in active, "wrong free span")

    _, step, norm, q = solve_box(x, active, core=False)
    b = max(map(abs, step))
    require(b < (1 - q) * RADIUS, "active box fails")
    # Exact quadratic remainder after subtracting the first Newton correction.
    center = x[D] - step[-1]
    error = 12 * norm * (b / (1 - q)) ** 2

    core = [row for row in active if FREE_SITE not in row[1:]]
    inv, _, core_norm, core_q = solve_box(x, core, core=True)
    correction = core_norm * core_q / (1 - core_q)
    weights = [v for v, row in zip(inv[-1], core, strict=True) if row.kind != "bond"]
    require(len(weights) == 21 and min(weights) > correction, "nonpositive multiplier")

    growth = (min(weights) - correction) / (2 * (core_norm + correction))
    require(growth > F("0.000028"), "weak growth certificate")

    def lower(value: F, digits: int = 12) -> str:
        scale = 10**digits
        integer = value * scale // 1
        return f"{integer // scale}.{integer % scale:0{digits}d}"

    def upper(value: F, digits: int = 12) -> str:
        return lower(value + F(1, 10**digits), digits)

    require(error < F(1, 10**19), "tolerance enclosure too wide")
    return {
        "full_dimension": len(active),
        "core_dimension": len(core),
        "active_inequalities": len(weights),
        "inactive_inequalities": len(inactive),
        "inactive_slack_lower": lower(min(margins)),
        "full_inverse_norm_upper": upper(norm),
        "full_q_upper": upper(q),
        "step_norm_upper": upper(b, 18),
        "core_inverse_norm_upper": upper(core_norm),
        "core_q_upper": upper(core_q),
        "multiplier_loss_upper": upper(correction),
        "multiplier_lower": lower(min(weights) - correction),
        "growth_lower": lower(growth),
        "delta_lower": lower((center - error) / 2, 22),
        "delta_upper": upper((center + error) / 2, 22),
    }


if __name__ == "__main__":
    print(json.dumps(certify(seed()), indent=2))
