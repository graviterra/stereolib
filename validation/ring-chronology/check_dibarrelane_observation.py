"""Replay the 13-carbon core of Suzuki et al., JOC 2014, acid 9.

Supply the original bytes of https://doi.org/10.1021/jo5003455.s002
(https://ndownloader.figshare.com/files/3950548). The fixed-format reader
only handles this deposit. Results use rounded coordinates without uncertainty
propagation. Each zero-torsion span holds that path's lengths and angles fixed.
"""

import argparse
import hashlib
import json
import math
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path

SHA256 = "7e0e9efc42d5b3b8e984b75577441faba6161182a4b361535e7ad728a794f3fe"
LABEL = {
    "A": 8,
    "B": 13,
    "X": 3,
    "U": 10,
    "C": 11,
    "V": 12,
    "W": 9,
    "D": 6,
    "Y": 14,
    "M": 2,
    "N": 1,
    "P": 4,
    "Q": 5,
}
CHAINS = ("AXB", "AUCVB", "AWDYB", "XMNC", "XPQD")


def canonical(path):
    return min(path, path[::-1])


def number(token):
    return float(token.split("(")[0])


def read_cif(raw):
    if hashlib.sha256(raw).hexdigest() != SHA256:
        raise ValueError(
            "expected original jo5003455_si_002.cif bytes (SHA-256 mismatch)"
        )
    data = raw.decode("ascii").split("data_biscooh")[1]
    labels = {f"C{index}": name for name, index in LABEL.items()}
    cell = {}
    points = {}
    table = {2: {}, 3: {}, 4: {}}
    for line in data.splitlines():
        row = line.split()
        if not row:
            continue
        if row[0].startswith("_cell_"):
            cell[row[0]] = number(row[1])
        elif row[0] in labels and row[1] == "C":
            points[labels[row[0]]] = tuple(Fraction(s.split("(")[0]) for s in row[2:5])
        elif row[0] in labels and row[1] in labels:
            size = {5: 2, 7: 3, 10: 4}[len(row)]
            if all(site in labels for site in row[:size]):
                key = canonical("".join(labels[site] for site in row[:size]))
                table[size][key] = number(row[size])

    # This monoclinic asymmetric unit already contains one intact molecule.
    a, b, c = (cell["_cell_length_" + axis] for axis in "abc")
    beta = math.radians(cell["_cell_angle_beta"])
    coords = {
        k: (a * x + c * z * math.cos(beta), b * y, c * z * math.sin(beta))
        for k, (x, y, z) in points.items()
    }
    edges = {canonical(a + b) for chain in CHAINS for a, b in pairwise(chain)}
    if points.keys() != LABEL.keys() or edges != table[2].keys():
        raise ValueError("core mapping disagrees with CIF")
    return coords, table, points


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def cross(x, y):
    a, b, c = x
    u, v, w = y
    return b * w - c * v, c * u - a * w, a * v - b * u


def angle(a, b, c):
    u, v = sub(a, b), sub(c, b)
    return math.degrees(math.atan2(math.hypot(*cross(u, v)), dot(u, v)))


def bridge(a, b, c, d):
    u, v, w = sub(b, a), sub(c, b), sub(d, c)
    n, m = cross(u, v), cross(v, w)
    triple = dot(n, w)
    theta = math.atan2(math.hypot(*v) * triple, dot(n, m))
    # r(t)^2 - r(0)^2 = 2 |u| |w| sin(alpha) sin(beta) (1 - cos(t)).
    gain = 2 * math.hypot(*n) * math.hypot(*m) * (1 - math.cos(theta)) / dot(v, v)
    eclipsed = math.sqrt(math.dist(a, d) ** 2 - gain)
    return math.degrees(theta), triple, eclipsed


def paths(edges):
    """All simple three-edge paths from the unique degree-four site to degree-three sites."""
    graph = {v: set() for v in LABEL}
    for a, b in edges:
        graph[a].add(b)
        graph[b].add(a)
    (x,) = [v for v in graph if len(graph[v]) == 4]
    found = {
        x + a + b + c
        for a in graph[x]
        for b in graph[a]
        for c in graph[b]
        if len({x, a, b, c}) == 4 and len(graph[c]) == 3
    }
    if found != {"XAUC", "XBVC", "XMNC", "XAWD", "XBYD", "XPQD"}:
        raise ValueError("unexpected bridge paths")
    angles = {canonical(a + b + c) for b in graph for a, c in combinations(graph[b], 2)}
    return sorted(found), sorted(angles)


def limits(values):
    return [min(values), max(values)]


def analyze(raw):
    coords, table, fractional = read_cif(raw)
    bridges, wedges = paths(table[2])
    lengths = {a + b: math.dist(coords[a], coords[b]) for a, b in table[2]}
    angles = {k: angle(*(coords[v] for v in k)) for k in wedges}
    details = {k: bridge(*(coords[v] for v in k)) for k in bridges}
    # Compare against the CIF geometry tables, allowing for coordinate rounding.
    errors = {}
    for size, measured, tolerance in [
        (2, lengths, 0.002),
        (3, angles, 0.1),
        (4, {k: v[0] for k, v in details.items()}, 0.1),
    ]:
        err = max(abs(y - table[size][canonical(k)]) for k, y in measured.items())
        if err > tolerance:
            raise ValueError(f"CIF geometry mismatch for {size} sites: {err}")
        errors[size] = err

    mean = sum(lengths.values()) / len(lengths)
    spans = {}
    for site in "CD":
        r = math.dist(coords["X"], coords[site])
        flat = {k: v[2] for k, v in details.items() if k[-1] == site}
        spans["X" + site] = {
            "observed_A": r,
            "observed_over_core_mean_bond": r / mean,
            "eclipsed_A": flat,
            "eclipsed_spread_A": max(flat.values()) - min(flat.values()),
        }
    # Graph automorphisms permute these six paths. An improper isometry
    # negates their determinant sum. Moving each site by at most epsilon
    # changes each vector by <= 2 epsilon. Expand trilinearly and bound
    # each term by the product of its vector lengths.
    # The fractional-to-Cartesian determinant is a*b*c*sin(beta) > 0,
    # so the sign can also be certified exactly from the printed decimals.
    exact = sum(
        dot(
            cross(sub(fractional[b], fractional[a]), sub(fractional[c], fractional[b])),
            sub(fractional[d], fractional[c]),
        )
        for a, b, c, d in bridges
    )
    chi = sum(v[1] for v in details.values())
    radius = 0.037
    upper = math.ceil(max(lengths.values()) * 1000) / 1000
    change = 6 * ((upper + 2 * radius) ** 3 - upper**3)
    if exact <= 0 or chi <= change:
        raise ValueError("handedness bound failed for the deposited orientation")
    return {
        "doi": "10.1021/jo5003455.s002",
        "sha256": SHA256,
        "sample": "acid 9, 173 K, C7 substituent excluded",
        "cif_carbon_numbers": LABEL,
        "core_bonds": len(lengths),
        "bond_range_A": limits(lengths.values()),
        "mean_bond_A": mean,
        "core_angles": len(angles),
        "angle_range_deg": limits(angles.values()),
        "ideal_span_over_unit_bond": 5 / 3,
        "spans": spans,
        "path_torsions_deg": {k: v[0] for k, v in details.items()},
        "sum_of_six_triple_products_A3": chi,
        "exact_sum_in_fractional_coordinates": str(exact),
        "sensitivity": {
            "upper_bond_length_A": upper,
            "max_motion_per_site_A": radius,
            "absolute_change_bound_A3": change,
        },
        "max_table_discrepancy_by_path_size_A_or_deg": errors,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cif", type=Path)
    args = parser.parse_args()
    try:
        report = analyze(args.cif.read_bytes())
    except (OSError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
