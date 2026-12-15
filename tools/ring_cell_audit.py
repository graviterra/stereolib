"""Physical-cell audit of Seidel & Koleva's beta-cyclodextrin 10.41-hydrate.

https://doi.org/10.1107/S160053680904865X, data block I. Read the pinned
CIF, omit water and hydrogen, and use the major O5/C6 positions. The
host order agrees with validation/ring-chronology/check_all_view_molecules.py.

Each Cartesian coordinate is enclosed at the printed central values and
over a box varying all fractional coordinates, a, b, c and beta by one
printed standard uncertainty simultaneously. This is deterministic
sensitivity analysis, with no confidence level or disorder model. The
metric is intramolecular, with no lattice translations. Hands use the
three heavy neighbors in ascending index order, without CIP priorities.
Additional independent Euclidean displacements permit bonds to stretch.
See docs/papers/ring-motion-manuscript/physical-cell.md for the proof.

--witness prints a rational approximation in angstroms suitable for
ring_star_audit.py. The ordinary report distinguishes the rounding bound
from cell and coordinate sensitivity. No floating-point operations.
"""

import argparse
import json
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
from itertools import combinations
from math import ceil, factorial, floor, isqrt
from pathlib import Path

CIF = (
    Path(__file__).resolve().parents[1]
    / "output/six-vertex-manuscript/all-views/chemistry/e-65-o3162-sup1.cif"
)
DIGEST = "8b4a6b05d6c9e752c793be19e1d432758f8911a3ba560c1e425e90d82a2a06b9"
SCALE = 10**12


def require(test: bool, message: str) -> None:
    if not test:
        raise ValueError(message)


@dataclass(frozen=True)
class Interval:
    lo: F
    hi: F

    def __add__(self, other: "Interval") -> "Interval":
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other: "Interval") -> "Interval":
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other: "Interval") -> "Interval":
        p = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(p), max(p))

    def grid(self, scale: int) -> "Interval":
        return Interval(
            F(floor(self.lo * scale), scale), F(ceil(self.hi * scale), scale)
        )


def measurement(value: str, vary: bool) -> Interval:
    main, _, digits = value.partition("(")
    x = F(main)
    places = len(main.partition(".")[2])
    error = F(int(digits[:-1]), 10**places) if vary and digits else F(0)
    return Interval(x - error, x + error)


def arctan_unit(n: int) -> Interval:
    """Alternating bounds for atan(1/n), n > 1."""
    total = sum((F((-1) ** k, (2 * k + 1) * n ** (2 * k + 1)) for k in range(14)), F(0))
    return Interval(total, total + F(1, 29 * n**29))


def cell_trig(beta: Interval) -> tuple[Interval, Interval]:
    """Enclose cos(beta), sin(beta) for beta between 90 and 140 degrees.

    Twice applying the tangent doubling identity at atan(1/5) gives
    5/12 then 120/119. Subtracting atan(1/239) gives tangent one in
    the first quadrant. Thus pi = 16 atan(1/5) - 4 atan(1/239).
    """
    a, b = arctan_unit(5), arctan_unit(239)
    pi = Interval(16 * a.lo - 4 * b.hi, 16 * a.hi - 4 * b.lo)
    t = Interval((beta.lo - 90) * pi.lo / 180, (beta.hi - 90) * pi.hi / 180).grid(
        10**18
    )
    require(0 <= t.lo <= t.hi <= 1, "outside monotone Taylor range")

    def lower(x: F, parity: int) -> F:
        return sum(
            (
                (-1) ** k * x ** (2 * k + parity) / factorial(2 * k + parity)
                for k in range(8)
            ),
            F(0),
        )

    # Alternating through k=7 gives a lower bound. The next term
    # gives an upper bound. -sin(t) and cos(t) both decrease.
    neg_sin = Interval(-lower(t.hi, 1) - t.hi**17 / factorial(17), -lower(t.lo, 1))
    cos = Interval(lower(t.hi, 0), lower(t.lo, 0) + t.lo**16 / factorial(16))
    return neg_sin.grid(10**16), cos.grid(10**16)


def host(path: Path) -> tuple[dict, dict, list[str], dict]:
    """Read only the fixed, digest-checked layout of this one deposition."""
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == DIGEST, "unexpected CIF digest")
    rows = [line.split() for line in raw.decode().splitlines()]
    fields = {r[0]: r[1] for r in rows if len(r) == 2 and r[0].startswith("_cell_")}
    require(
        fields["_cell_angle_alpha"] == fields["_cell_angle_gamma"] == "90",
        "expected unique axis b",
    )
    sites = {
        r[1]: r for r in rows if len(r) == 12 and r[0] in ("C", "O") and "'" not in r[1]
    }
    bonds = [
        (r[0], r[1], r[3])
        for r in rows
        if len(r) == 5
        and r[2] == "."
        and r[4] == "?"
        and r[0] in sites
        and r[1] in sites
    ]
    names = ["C1"]
    for name in names:
        for a, b, _ in bonds:
            if name in (a, b):
                neighbor = b if a == name else a
                if neighbor not in names:
                    names.append(neighbor)
    index = {name: i for i, name in enumerate(names)}
    edges = {
        (index[a], index[b]): measurement(d, False).lo
        for a, b, d in bonds
        if a in index
    }
    require(
        len(names) == 77
        and len(edges) == 84
        and sum(n.startswith("C") for n in names) == 42,
        "unexpected major-site component",
    )
    require(
        {n: sites[n][9] for n in names if sites[n][9] != "1"}
        == {"C6": "0.917(5)", "O5": "0.917(5)"},
        "wrong disorder selection",
    )
    return fields, sites, names, edges


def cartesian(fields: dict, sites: dict, names: list[str], vary: bool) -> list:
    """Exact cell formula (au + cw cos beta, bv, cw sin beta) in boxes."""
    a, b, c = (measurement(fields["_cell_length_" + s], vary) for s in "abc")
    cos_beta, sin_beta = cell_trig(measurement(fields["_cell_angle_beta"], vary))
    result = []
    for n in names:
        u, v, w = (measurement(value, vary) for value in sites[n][2:5])
        result.append((a * u + c * w * cos_beta, b * v, c * w * sin_beta))
    return result


def rounded(points: list) -> list[list[F]]:
    """Closest grid point to box midpoint, verified against both endpoints."""
    result = []
    for point in points:
        row = []
        for x in point:
            q = F(round(SCALE * (x.lo + x.hi) / 2), SCALE)
            require(
                q - F(1, SCALE) <= x.lo <= x.hi <= q + F(1, SCALE),
                "central enclosure too wide for witness",
            )
            row.append(q)
        result.append(row)
    return result


def witness(path: Path = CIF) -> dict:
    fields, sites, names, edges = host(path)
    points = rounded(cartesian(fields, sites, names, False))
    return {
        "sites": [list(map(str, p)) for p in points],
        "edges": list(map(list, edges)),
    }


def ray(points, i, j):
    return tuple(x - y for x, y in zip(points[j], points[i], strict=True))


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def det(u, v, w):
    return (
        u[0] * (v[1] * w[2] - v[2] * w[1])
        + u[1] * (v[2] * w[0] - v[0] * w[2])
        + u[2] * (v[0] * w[1] - v[1] * w[0])
    )


def cross(u, v):
    return [
        u[(i + 1) % 3] * v[(i + 2) % 3] - u[(i + 2) % 3] * v[(i + 1) % 3]
        for i in range(3)
    ]


def point(x: F) -> Interval:
    return Interval(x, x)


def norm_bounds(v) -> Interval:
    d = dot(v, v)
    scale = 10**15
    lo = isqrt(floor(max(0, d.lo) * scale**2))
    hi = isqrt(floor(d.hi * scale**2)) + 1
    return Interval(F(lo, scale), F(hi, scale))


TARGET = (26, 23, 31)  # C41 between O34 and C42


def angle_threshold(points: list) -> dict:
    """A separating direction for the lower bound and three moves for the upper.

    The constants can be found numerically. Only the rational certificates
    and the support inequalities from the note are needed for verification.
    """
    i, j, k = TARGET
    u, v = ray(points, i, j), ray(points, i, k)
    s = [x + y for x, y in zip(u, v, strict=True)]
    d = ray(points, k, j)
    lo, hi = F("0.1127091112"), F("0.1127091113")
    t = [F(x, 10**14) for x in (-94673677355713, 26847282653818, 17779714003670)]
    a, b = F("1.450208301"), F("1.377278433")
    h = dot(t, t)
    require(h <= 1 and min(a, b) > 0, "invalid support direction or weight")
    adjusted = [x + point(lo * (1 / b - 1 / a) * y) for x, y in zip(s, t, strict=True)]
    support = dot(list(map(point, t)), d)
    penalty = lo * (2 + (1 + h + a * a) / (2 * a) + (1 + h + b * b) / (2 * b))
    require(
        norm_bounds(adjusted).hi + penalty < support.lo,
        "dual certificate does not preserve an obtuse angle",
    )

    # Directions for the center, then its two neighbors, scaled by 10^14.
    moves = {}
    displaced = points.copy()
    for idx, raw in zip(
        TARGET,
        (
            (-23880404842074, -89678196407969, 37249796691958),
            (81749692149832, 43325440690648, -37945935518427),
            (-51400843003646, 84605607884926, -14136635134869),
        ),
        strict=True,
    ):
        e = [hi * x / 10**14 for x in raw]
        require(dot(e, e) <= hi**2, "oversize counterexample displacement")
        moves[str(idx)] = list(map(str, e))
        displaced[idx] = [x + point(y) for x, y in zip(points[idx], e, strict=True)]
    require(
        dot(ray(displaced, i, j), ray(displaced, i, k)).lo > 0,
        "counterexample did not turn the angle acute",
    )
    return {
        "center_and_neighbors": list(TARGET),
        "strict_lower_angstrom": str(lo),
        "strict_upper_angstrom": str(hi),
        "acute_displacements_angstrom": moves,
    }


def half_hull_distance(points: list, i: int, neighbors: tuple[int, ...]) -> Interval:
    """Strictly obtuse rays make the closest point internal to their simplex."""
    rays = [ray(points, i, j) for j in neighbors]
    if len(rays) == 1:
        length = norm_bounds(rays[0])
        return Interval(length.lo / 2, length.hi / 2)
    j, k = neighbors[:2]
    base = ray(points, j, k)
    if len(rays) == 2:
        num = norm_bounds(cross(*rays))
        den = norm_bounds(base)
    else:
        volume = det(*rays)
        num = Interval(max(volume.lo, -volume.hi), max(volume.hi, -volume.lo))
        den = norm_bounds(cross(base, ray(points, j, neighbors[2])))
    require(den.lo > 0 and num.lo > 0, "degenerate triangle or tetrahedron")
    return Interval(num.lo / (2 * den.hi), num.hi / (2 * den.lo))


def first(cases: list) -> dict:
    """Isolate one minimizer and enclose its radius between adjacent 10^-10 ticks."""
    best, second = sorted(cases, key=lambda z: z[0].lo)[:2]
    value, indices = best
    require(value.hi < second[0].lo, "unresolved competing minimum")
    scale = 10**10
    tick = floor(value.lo * scale)
    require(
        tick < value.lo * scale and value.hi * scale < tick + 1,
        "increase enclosure precision",
    )
    return {
        "indices": indices,
        "strict_lower_angstrom": str(F(tick, scale)),
        "strict_upper_angstrom": str(F(tick + 1, scale)),
    }


def stability(points: list, edges: dict) -> dict:
    """Separate graph recovery, full-star independence and all-order regularity.

    Input must already pass the injectivity, obtuseness and rank checks.
    Radius formulas and the distinction between minima and infima are
    proved in physical-cell.md.
    """
    adj = [set() for _ in points]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    cutoff, rank, order = [], [], []
    for i, j in combinations(range(len(points)), 2):
        d = norm_bounds(ray(points, i, j))
        gap = point(F(2)) - d if j in adj[i] else d - point(F(2))
        require(gap.lo > 0, "graph mismatch")
        cutoff.append((Interval(gap.lo / 2, gap.hi / 2), [i, j]))
    for i, ids in enumerate(adj):
        require(1 <= len(ids) <= 3, "expected at most three rays")
        neighbors = tuple(sorted(ids))
        rank.append((half_hull_distance(points, i, neighbors), [i, *neighbors]))
        if len(ids) >= 2:
            for subset in combinations(neighbors, len(ids) - 1):
                order.append((half_hull_distance(points, i, subset), [i, *subset]))
    return {
        "cutoff_failure_infimum": first(cutoff),
        "star_rank_loss_minimum": first(rank),
        "irregular_height_order_infimum": first(order),
    }


def certify(points: list, edges: dict, central: bool) -> dict:
    """All comparisons use squared distances or determinants, before display rounding."""
    adj = [set() for _ in points]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    shortest = F(1000)
    longest = F(0)
    clearance = F(1000)
    for i, j in combinations(range(len(points)), 2):
        v = ray(points, i, j)
        d = dot(v, v)
        if j in adj[i]:
            shortest = min(shortest, d.lo)
            longest = max(longest, d.hi)
            if central:
                reported = edges[(i, j)] if (i, j) in edges else edges[(j, i)]
                require(
                    (reported - F(1, 1000)) ** 2
                    < d.lo
                    <= d.hi
                    < (reported + F(1, 1000)) ** 2,
                    "bond disagrees with CIF by at least 0.001 angstrom",
                )
        else:
            clearance = min(clearance, d.lo)
    dots = []
    hands = {}
    volumes = []
    radius = F("0.113")
    bend_radius = radius if central else F("0.108")
    # 2+2 sqrt(2) < 4.829. For the central geometry the one exceptional
    # bend gets its own sharper dual certificate below.
    require((F("4.829") - 2) ** 2 > 8, "bad parallelogram bound")
    for i, neighbors in enumerate(adj):
        arms = {j: ray(points, i, j) for j in sorted(neighbors)}
        for j, k in combinations(arms, 2):
            u, v = arms[j], arms[k]
            dots.append(dot(u, v).hi)
            if central and (i, j, k) == TARGET:
                continue
            diff = norm_bounds(ray(points, j, k))
            total = norm_bounds([x + y for x, y in zip(u, v, strict=True)])
            require(
                diff.lo - total.hi > F("4.829") * bend_radius,
                "perturbation could change obtuseness",
            )
        if len(arms) == 3:
            vol = det(*arms.values())
            require(vol.lo > 0 or vol.hi < 0, "unresolved local orientation")
            hands[str(i)] = 1 if vol.lo > 0 else -1
            volumes.append(max(vol.lo, -vol.hi))
    require(
        len(dots) == 126 and len(hands) == 35 and max(dots) < 0,
        "angle or center test failed",
    )
    # Weighted endpoint average minus at most two quarter-length variances.
    gap = min(shortest, clearance) - longest / 2
    require(gap > 0, "nonincident segments not certified apart")
    require(
        longest < (2 - 2 * radius) ** 2 and clearance > (2 + 2 * radius) ** 2,
        "two-angstrom cutoff fails under perturbation",
    )
    require(
        gap > (2 * radius) ** 2 and shortest > (2 * radius) ** 2,
        "inadequate clearance after perturbation",
    )
    # In particular rank loss and order failure near the tabulated thresholds
    # can occur without coincident sites or crossing nonincident edges.
    require(
        min(gap, shortest) > F("0.8") ** 2, "insufficient 0.4 angstrom safety margin"
    )
    length = F(isqrt(floor(longest * 10**12)) + 1, 10**6)
    require(
        min(volumes) > (length + 2 * radius) ** 3 - length**3,
        "perturbation could reverse a hand",
    )
    for i, neighbors in enumerate(adj):
        if len(neighbors) == 2:
            v, w = (ray(points, i, j) for j in neighbors)
            require(
                norm_bounds(cross(v, w)).lo > (length + 2 * radius) ** 2 - length**2,
                "two-neighbor star could lose independence",
            )

    def lower(x):
        return isqrt(floor(x * 10**12))

    return {
        "bond_lower_microangstrom": lower(shortest),
        "bond_upper_microangstrom": lower(longest) + 1,
        "nonbond_lower_microangstrom": lower(clearance),
        "nonincident_segment_gap_lower_microangstrom": lower(gap),
        "bend_count": len(dots),
        "max_dot_upper_millionths_angstrom2": ceil(max(dots) * 10**6),
        "min_abs_det_lower_millionths_angstrom3": floor(min(volumes) * 10**6),
        "extra_radius_preserving_hands_cutoff_and_separation_angstrom": str(radius),
        "extra_radius_preserving_other_125_bends_angstrom"
        if central
        else "extra_radius_preserving_all_bends_angstrom": str(bend_radius),
        "hands": hands,
    }


def audit(path: Path = CIF) -> dict:
    fields, sites, names, edges = host(path)
    require(
        [names[i] for i in TARGET] == ["C41", "O34", "C42"], "unexpected limiting bend"
    )
    central = cartesian(fields, sites, names, False)
    perturbed = cartesian(fields, sites, names, True)
    # Include the separate rational export in the wider check.
    for p, q in zip(perturbed, rounded(central), strict=True):
        require(
            all(x.lo <= y <= x.hi for x, y in zip(p, q, strict=True)),
            "witness outside coordinate box",
        )
    exact = certify(central, edges, True)
    box = certify(perturbed, edges, False)
    threshold = angle_threshold(central)
    rational = [[point(x) for x in p] for p in rounded(central)]
    require(angle_threshold(rational) == threshold, "rounded threshold mismatch")
    certify(rational, edges, True)
    margins = stability(central, edges)
    require(stability(rational, edges) == margins, "rounded radius mismatch")
    require(
        F(margins["irregular_height_order_infimum"]["strict_upper_angstrom"])
        < F("0.4"),
        "rank and order thresholds outside controlled range",
    )
    require(exact["hands"] == box["hands"], "orientation discrepancy")
    cos_beta, sin_beta = cell_trig(measurement(fields["_cell_angle_beta"], False))
    return {
        "cif_sha256": DIGEST,
        "doi": "10.1107/S160053680904865X",
        "host": "C1 component, heavy atoms, major O5 and C6, no periodic images",
        "cell": {
            k: v
            for k, v in fields.items()
            if k.startswith(("_cell_length_", "_cell_angle_"))
        },
        "central_cos_beta": [str(cos_beta.lo), str(cos_beta.hi)],
        "central_sin_beta": [str(sin_beta.lo), str(sin_beta.hi)],
        "box": "Independent +/- one printed standard uncertainty per fractional coordinate, a, b, c, beta. No confidence claim.",
        "labels": names,
        "bonds": len(edges),
        "independent_cycles": len(edges) - len(names) + 1,
        "nonbonded_pairs": len(names) * (len(names) - 1) // 2 - len(edges),
        "host_graph_recovery_cutoff_angstrom": 2,
        "hand_order": "rays from center to heavy neighbors by increasing zero-based index",
        "hands": exact.pop("hands"),
        "witness_max_axis_error_angstrom": str(F(1, SCALE)),
        "central_bond_error_vs_cif_below_angstrom": "1/1000",
        "central": exact,
        "first_right_angle_central_and_witness": threshold,
        "margins_central_and_witness": margins,
        "one_su_box_and_witness": {k: v for k, v in box.items() if k != "hands"},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cif", type=Path, default=CIF)
    parser.add_argument("--witness", action="store_true")
    args = parser.parse_args()
    try:
        print(
            json.dumps(witness(args.cif) if args.witness else audit(args.cif), indent=2)
        )
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
