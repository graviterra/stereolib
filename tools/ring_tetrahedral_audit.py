"""Numerical controls for equilateral tetrahedral carbon cycles.

Run with no arguments for three sizes, or --case R K for one radius and
number of lifted sites. Add --coordinates to include the all-positive pose
as zero-based xyz rows in cyclic order. Negating any lifted z is a sign flip.
Lengths are in C-C bond units. No hydrogens or force field are used here.
"""

import argparse
import json
from itertools import combinations
from math import acos, atan2, cos, dist, fsum, pi, sin, sqrt, tau
from typing import TypeAlias

Point: TypeAlias = tuple[float, float, float]
TOL = 1e-8
DEFAULTS = ((4, 12), (8, 24), (20, 48))


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(f"numerical control failed: {message}")


def unit(angle: float) -> complex:
    return complex(cos(angle), sin(angle))


def det(a: complex, b: complex) -> float:
    return (a.conjugate() * b).imag


def audit(radius: int, k: int, coordinates: bool = False) -> dict[str, object]:
    m = radius // 2
    spacing = 2 * m + 2
    n = spacing * k
    if radius < 4 or k < 12 or n > 4096:
        raise ValueError("require R >= 4, K >= 12 and K*(2*floor(R/2)+2) <= 4096")
    s, t = sqrt(2 / 3), sqrt(1 / 3)
    phi = pi / k
    beta = acos(1 / 3) / 2 + phi
    y = (1 / 3 - s * cos(beta)) / sin(beta)
    require(abs(y) < t, "positive squared height")
    h = sqrt(t * t - y * y)
    xy: list[complex] = []
    p = 0j
    for j in range(k):
        e = unit(-2 * j * phi)
        g = unit(-(2 * j + 1) * phi)
        for _ in range(m):
            xy.extend((p, p + complex(s, -t) * e))
            p += 2 * s * e
        xy.extend((p, p + complex(s, y) * g))
        p += 2 * s * g
    require(abs(p) < TOL and len(xy) == n, "closure")
    lifts = list(range(spacing - 1, n, spacing))
    sites = set(lifts)
    xyz = [(z.real, z.imag, h if i in sites else 0.0) for i, z in enumerate(xy)]
    alternate = [
        (a, b, -c if (i // spacing) % 2 else c) for i, (a, b, c) in enumerate(xyz)
    ]

    # The projected cycle winds once clockwise with every edge advancing.
    center = sum(xy[::spacing]) / k
    rays = [z - center for z in xy]
    turns = [
        atan2(-w.imag, w.real)
        for i in range(n)
        for w in (rays[i - 1].conjugate() * rays[i],)
    ]
    require(
        min(turns) > 0 and max(turns) < pi and abs(fsum(turns) - tau) < TOL,
        "clockwise projection",
    )
    minimum = min(abs(a - b) for a, b in combinations(xy, 2))
    require(minimum > TOL, "distinct projected labels")
    for pose in (xyz, alternate):
        for i in range(n):
            a, b, c = pose[i - 1], pose[i], pose[(i + 1) % n]
            require(abs(dist(a, b) - 1) < TOL, "bond length")
            dot = sum((a[j] - b[j]) * (c[j] - b[j]) for j in range(3))
            require(abs(dot + 1 / 3) < TOL, "tetrahedral angle")
    for i in range(n):
        for step in range(1, radius + 1):
            j = (i + step) % n
            require(i not in sites or j not in sites, "independent lifts")
            require(
                abs(dist(xyz[i], xyz[j]) - dist(alternate[i], alternate[j])) < TOL,
                "local invariance",
            )

    # Linear registration starts with three planar sites. Every later site
    # sees three earlier planar sites, even immediately across a lifted site.
    planar: list[int] = []
    areas: list[float] = []
    max_hops = 0
    for i in range(n):
        if len(planar) >= 3:
            a, b, c = planar[-3:]
            max_hops = max(max_hops, i - a)
            areas.append(abs(det(xy[b] - xy[a], xy[c] - xy[a])))
        if i not in sites:
            planar.append(i)
    require(
        planar[:3] == [0, 1, 2] and min(areas) > TOL and max_hops <= radius,
        "noncollinear anchor triples within range",
    )

    # Evaluate each ordinary-length gap by placing two lifted sites first
    # together and then on opposite sides of the plane.
    adjacent = 2 * (m * s + s * cos(phi) + y * sin(phi))
    gaps: list[float] = []
    for a, b in combinations(range(k), 2):
        u, v = xyz[lifts[a]], xyz[lifts[b]]
        d = dist(u, v)
        opposite: Point = (v[0], v[1], -v[2])
        across = dist(u, opposite)
        require(
            abs(d - adjacent * sin((b - a) * phi) / sin(phi)) < TOL,
            "regular lift polygon",
        )
        gap = 4 * h * h / (across + d)
        require(abs(across - d - gap) < TOL, "ordinary length gap")
        gaps.append(gap)

    result: dict[str, object] = {
        "r": radius,
        "k": k,
        "m": m,
        "carbons": n,
        "lift_spacing_bonds": spacing,
        "local_pairs_checked": n * radius,
        "registration_max_hops": max_hops,
        "minimum_anchor_double_area": round(min(areas), 9),
        "minimum_projected_separation": round(minimum, 9),
        "lift_height": round(h, 9),
        "adjacent_projected_distance": round(adjacent, 9),
        "consecutive_queries_error_supremum": round(max(gaps) / 2, 9),
        "star_queries_error_supremum": round(min(gaps) / 2, 9),
    }
    if coordinates:
        result["lift_indices"] = lifts
        result["xyz"] = [[round(c, 10) or 0.0 for c in row] for row in xyz]
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", nargs=2, type=int, metavar=("R", "K"))
    parser.add_argument("--coordinates", action="store_true")
    args = parser.parse_args()
    cases = [args.case] if args.case else DEFAULTS
    try:
        results = [audit(r, k, args.coordinates) for r, k in cases]
    except ValueError as exc:
        parser.error(str(exc))
    print(
        json.dumps(
            {"units": "C-C bond length", "tolerance": TOL, "cases": results}, indent=2
        )
    )


if __name__ == "__main__":
    main()
