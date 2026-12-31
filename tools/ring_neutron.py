"""Recalculate the 1982 trans-cyclooctenyl neutron geometry.

Run python3 -B tools/ring_neutron.py. Lengths in angstroms and angles in
degrees. The central-value reconstruction uses binary64 arithmetic. It
is a replay of the published data, not a new measurement.

O. Ermer and S. A. Mason, Acta Cryst. B 38 (1982), 2200-2206.
https://doi.org/10.1107/S0567740882008322
Use their Table 2 neutron rows (crystallographic atom labels), cell in
the abstract and Fig. 3b with the discussion on pp. 2203-2204. H1 and H2
are refined neutron coordinates here, not riding hydrogens. We analyze
one of the inversion-related images. Do not reduce y modulo one.
"""

import json
from itertools import combinations_with_replacement
from math import atan2, cos, degrees, hypot, radians, sin, sqrt

CELL = (10.963, 5.656, 14.873, 104.91, 122.75, 76.18)
TABLE = {
    "C1": (-1119, 12432, 3631),
    "C2": (-869, 9964, 3466),
    "C8": (-1890, 13740, 4220),
    "H1": (-1092, 13442, 3124),
    "C3": (-1086, 8677, 2399),
    "H2": (-939, 8916, 3942),
}
Vector = tuple[float, float, float]


def dot(u: Vector, v: Vector) -> float:
    return sum(a * b for a, b in zip(u, v, strict=True))


def add(u: Vector, v: Vector) -> Vector:
    return u[0] + v[0], u[1] + v[1], u[2] + v[2]


def scale(s: float, v: Vector) -> Vector:
    return s * v[0], s * v[1], s * v[2]


def sub(u: Vector, v: Vector) -> Vector:
    return add(u, scale(-1, v))


def unit(v: Vector) -> Vector:
    return scale(1 / hypot(*v), v)


def cross(u: Vector, v: Vector) -> Vector:
    a, b, c = u
    x, y, z = v
    return b * z - c * y, c * x - a * z, a * y - b * x


def coordinates() -> dict[str, Vector]:
    """Realize the cell in a right-handed Cartesian basis, a along x."""
    a, b, c, alpha, beta, gamma = CELL
    ca, cb, cg = (cos(radians(angle)) for angle in (alpha, beta, gamma))
    sg = sin(radians(gamma))
    cy = (ca - cb * cg) / sg
    cz = sqrt(1 - cb**2 - cy**2)
    return {
        name: scale(
            1e-4, (a * x + b * y * cg + c * z * cb, b * y * sg + c * z * cy, c * z * cz)
        )
        for name, (x, y, z) in TABLE.items()
    }


def turn(axis: Vector, u: Vector, v: Vector) -> float:
    """Right-handed angle about a unit axis, with both vectors transverse."""
    return degrees(atan2(dot(axis, cross(u, v)), dot(u, v)))


def chord(points: dict[str, Vector]) -> dict:
    """Reconstruct the E-adjusted carbon cosine from six squared distances."""

    def sq(i: str, j: str) -> float:
        v = sub(points[i], points[j])
        return dot(v, v)

    s, a, b, x, y, z = (
        sq(i, j)
        for i, j in [
            ("C1", "C2"),
            ("C8", "C1"),
            ("C3", "C2"),
            ("C8", "C2"),
            ("C1", "C3"),
            ("C8", "C3"),
        ]
    )
    l, r = s + a - x, y - s - b
    h = 2 * s * (x + y - s - z) - l * r
    spread = sqrt((4 * s * a - l * l) * (4 * s * b - r * r))
    return {
        "squared_lengths": {"s": s, "a": a, "b": b, "x": x, "y": y, "z": z},
        "center": x + y - s - l * r / (2 * s),
        "half_width": spread / (2 * s),
        "cos_delta": -h / spread,
    }


def threshold(data: dict, left: float, right: float) -> float:
    """Strict lower bound on the E 1-4 squared chord given both radii."""
    if not (0 <= left < 45 and 0 <= right < 45):
        raise ValueError("requires both radii below 45 degrees")
    return data["center"] + data["half_width"] * sin(radians(left + right))


def cone(delta: float, left: float, right: float) -> dict:
    """Least covering arc for independent deviations in the carbon sector.

    Azimuth 0 is the left carbon. The E-corrected right carbon is at
    -delta. The code also covers the case of one interval containing
    the other, for the stated unsigned angles.
    """
    if not (0 <= delta < 90 and 0 <= left < 45 and 0 <= right < 45):
        raise ValueError("outside the acute sector")
    lo, hi = min(-left, -delta - right), max(left, -delta + right)
    return {
        "span": [lo, hi],
        "center": (lo + hi) / 2,
        "radius": (hi - lo) / 2,
        "margin_squared": cos(radians((hi - lo) / 2)) ** 2,
        "strict_45": hi - lo < 90,
    }


def printed_box() -> dict:
    """Counterfactual radii using one reported standard uncertainty either way.

    The reported CCCC value is 138.1(1), giving delta <= 42.0.
    Bounds for the local deviations are 20.4(4) and 24.3(3).
    Use integer tenths for the comparison. No probability is assigned.
    """
    result = {}
    for sign, end, extremum in ((-1, "lower", "min"), (1, "upper", "max")):
        delta = 1800 - (1381 - sign)
        left, right = 204 + 4 * sign, 243 + 3 * sign
        result[end + "_angles"] = [delta / 10, left / 10, right / 10]
        result["unequal_" + extremum + "_width"] = (
            max(2 * left, 2 * right, delta + left + right) / 10
        )
        result["equalized_" + extremum + "_width"] = (delta + 2 * max(left, right)) / 10
    return result


def optimize(axis: Vector, rays: tuple[Vector, ...]) -> dict | None:
    """Search the supplied unit rays and non-antipodal pair bisectors."""
    best = None
    for a, b in combinations_with_replacement(rays, 2):
        if hypot(*add(a, b)) == 0:
            continue
        center = unit(add(a, b))
        least = min(dot(center, r) for r in rays)
        if least > 0 and (best is None or least**2 > best["margin_squared"]):
            best = {
                "center": turn(axis, rays[0], center),
                "radius": max(abs(turn(axis, center, r)) for r in rays),
                "margin_squared": least**2,
            }
    return best


def replay(points: dict[str, Vector]) -> dict:
    """Use the Table 2 image or its rigid transforms.

    The local turns are measured about C1 to C2 from each carbon to the
    reversed hydrogen. Their magnitudes correspond to the published
    departures. The decomposition presumes the angular branch of Fig. 3b.
    Cone centers use the convention of the printed image (negative
    corrected C3 azimuth), including after any orientation reversal.
    """
    bond = sub(points["C2"], points["C1"])
    axis = unit(bond)
    arms = [
        sub(points[t], points[s])
        for t, s in [("C8", "C1"), ("H1", "C1"), ("C3", "C2"), ("H2", "C2")]
    ]
    # Ermer and Mason average the mixed C-C=C-H torsions in this branch.
    # Work with the original arms projected perpendicular to the bond.
    p, q, r, s = [sub(v, scale(dot(v, axis), axis)) for v in arms]
    cc, ch, hc, hh = (turn(axis, x, y) for x, y in [(p, r), (p, s), (q, r), (q, s)])
    first = turn(axis, p, scale(-1, q))
    second = turn(axis, r, scale(-1, s))
    delta = 180 - abs(cc)
    left, right = abs(first), abs(second)
    # Independent route. Rotate raw arms into normals, sign and normalize
    # each individually, then compare the two unweighted end sums.
    a, b, c, d = [unit(cross(axis, v)) for v in arms]
    e = (a, scale(-1, b), scale(-1, c), d)
    z = (a, scale(-1, b), c, scale(-1, d))
    le = add(e[0], e[1])
    re = add(e[2], e[3])
    data = chord(points)
    data["unequal_threshold"] = threshold(data, left, right)
    data["equalized_threshold"] = threshold(data, max(left, right), max(left, right))
    return {
        "length_C1_C2": hypot(*bond),
        "torsions": {"C8_C3": cc, "C8_H2": ch, "H1_C3": hc, "H1_H2": hh},
        "signed_local_turns": [first, second],
        "delta": delta,
        "mixed_mean": (ch + hc) / 2,
        "magnitude_via_decomposition": delta - (left + right) / 2,
        "signed_E_azimuths": [turn(axis, a, v) for v in e],
        "E_end_means": [turn(axis, a, v) for v in (le, re)],
        "E_sum_dot": dot(le, re),
        "Z_sum_dot": dot(le, add(z[2], z[3])),
        "E_mean_cosine": dot(unit(le), unit(re)),
        "E_mean_turn": turn(axis, le, re),
        "E_actual": optimize(axis, e),
        "Z_actual": optimize(axis, z),
        "equal_limit": (90 - delta) / 2,
        "independent": cone(delta, left, right),
        "equalized": cone(delta, max(left, right), max(left, right)),
        "chord": data,
    }


def main() -> None:
    print(
        json.dumps(
            {
                "source": "https://doi.org/10.1107/S0567740882008322",
                "units": "angstrom, degree",
                "description": "Table 2 neutron rows with printed cell. Floating-point replay.",
                "axis": "C1 to C2. Relative E azimuths ordered C8, -H1, -C3, H2.",
                "coordinates": coordinates(),
                "result": replay(coordinates()),
                "reported_angle_sensitivity": printed_box(),
            },
            indent=2,
            sort_keys=True,
            allow_nan=False,
        )
    )


if __name__ == "__main__":
    main()
