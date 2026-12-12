"""Check the ring-closure angle bound and both Fourier factors in the proof.

The bound applies to a closed ring of fixed alkene axes with an odd sign
transport and two independent normal positions for each saturated tether.
Use --cif to check the dot products in the deposited twisted triene directly.
This option requires Gemmi for parsing. The spectral replay uses only Python.
"""

import argparse
import cmath
import math
from collections import defaultdict
from pathlib import Path

A = 0.75
DOUBLE = 1.34
L = 1.5
H2 = L**2 - A**2
TOL = 2e-7


def coefficients(n: int) -> tuple[float, float, float, float]:
    """Periodic half-sum norm, antiperiodic difference gap, and two angle bounds."""
    periodic = math.cos(math.pi / n)
    gap = 4 * math.sin(math.pi / (2 * n)) ** 2
    b = H2 * gap
    baseline = math.sqrt(L**2 - b)
    return (
        periodic,
        gap,
        (b / 2 - A * baseline) / L**2,
        (b / 2 - A * periodic * baseline) / L**2,
    )


def check_modes(n: int) -> None:
    # Actual boundary operators on each Fourier mode, including the last row.
    # Periodic averages use the mean-zero modes. Antiperiodic differences have
    # no zero mode. Completeness follows from the ordinary n-point DFT, with
    # the antiperiodic basis obtained by multiplying its rows by unit phases.
    periodic, gap, _, _ = coefficients(n)
    for sign in (1, -1):
        ratios = []
        for k in range(n):
            theta = (2 * k + int(sign < 0)) * math.pi / n
            mode = [cmath.exp(1j * theta * i) for i in range(n)]
            shifted = [*mode[1:], sign * mode[0]]
            if sign == 1:
                if k == 0:
                    continue
                assert abs(sum(mode)) < 1e-10
                observed = [(a + b) / 2 for a, b in zip(mode, shifted, strict=True)]
                eigenvalue = (1 + cmath.exp(1j * theta)) / 2
            else:
                observed = [b - a for a, b in zip(mode, shifted, strict=True)]
                eigenvalue = cmath.exp(1j * theta) - 1
            assert all(
                abs(y - eigenvalue * x) < 1e-10
                for x, y in zip(mode, observed, strict=True)
            )
            ratios.append(sum(abs(y) ** 2 for y in observed) / n)
        assert (
            abs(
                (max(ratios) if sign == 1 else min(ratios))
                - (periodic**2 if sign == 1 else gap)
            )
            < 1e-12
        )


def scale(x, c):
    return tuple(a * c for a in x)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y, strict=True))


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y, strict=True))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def midpoint(x, y):
    return scale(add(x, y), 0.5)


def verify_four_dimensional_equality(n: int) -> None:
    """Orthogonal planes give a sharp mathematical control in four dimensions."""
    c, gap, _, target = coefficients(n)
    h = math.sqrt(H2)
    d = math.sqrt(L**2 - H2 * gap)
    axes = [
        (math.cos(2 * math.pi * i / n), math.sin(2 * math.pi * i / n), 0, 0)
        for i in range(n)
    ]
    normals = [
        (0, 0, math.cos(math.pi * i / n), math.sin(math.pi * i / n)) for i in range(n)
    ]
    origin = (0.0, 0.0, 0.0, 0.0)
    left_base = origin
    for i, u in enumerate(axes):
        j = (i + 1) % n
        v = normals[i]
        following = normals[j] if j else scale(normals[0], -1)
        right_base = add(left_base, scale(u, DOUBLE + 2 * A))
        next_base = add(right_base, scale(add(u, axes[j]), d / (2 * c)))
        b = sub(right_base, scale(u, A))
        a = add(next_base, scale(axes[j], A))
        for sign in (-1, 1):
            p = add(right_base, scale(v, sign * h))
            q = add(next_base, scale(following, sign * h))
            assert all(
                abs(math.dist(x, y) - L) < 1e-10 for x, y in ((b, p), (p, q), (q, a))
            )
            assert abs(dot(sub(b, p), sub(q, p)) / L**2 - target) < 1e-10
            assert abs(dot(sub(a, q), sub(p, q)) / L**2 - target) < 1e-10
        left_base = next_base
    assert math.dist(left_base, origin) < 1e-10


def verify_cif(path: Path) -> None:
    import gemmi

    block = gemmi.cif.read_file(str(path))["polyene_3_twisted_exact"]
    cell = gemmi.UnitCell(
        *(
            float(block.find_value("_cell_" + key))
            for key in (
                "length_a",
                "length_b",
                "length_c",
                "angle_alpha",
                "angle_beta",
                "angle_gamma",
            )
        )
    )
    sites = defaultdict(dict)
    for atom, x, y, z, assembly, group in block.find(
        "_atom_site_",
        [
            "chemical_conn_number",
            "fract_x",
            "fract_y",
            "fract_z",
            "disorder_assembly",
            "disorder_group",
        ],
    ):
        key = (assembly, group)
        point = cell.orthogonalize(gemmi.Fractional(float(x), float(y), float(z)))
        options = sites[int(atom) - 1]
        assert key not in options
        options[key] = (point.x, point.y, point.z)
    assert set(sites) == set(range(12))
    n = len(sites) // 4
    axes = []
    transport_sign = 1
    for i in range(n):
        u = scale(
            sub(sites[4 * i + 2][".", "."], sites[4 * i + 1][".", "."]), 1 / DOUBLE
        )
        assert abs(dot(u, u) - 1) < TOL
        axes.append(u)
        directions = []
        for flank in (4 * i, 4 * i + 3):
            keys = sorted(sites[flank])
            assert len(keys) == 2 and keys[0][0] == keys[1][0]
            v = scale(sub(sites[flank][keys[1]], sites[flank][keys[0]]), 0.5)
            assert abs(dot(v, v) - H2) < TOL and abs(dot(v, u)) < TOL
            directions.append(v)
        relation = dot(*directions) / H2
        assert abs(abs(relation) - 1) < TOL
        transport_sign *= 1 if relation > 0 else -1
    assert transport_sign == -1

    ds, shifts, couplings, cosines = [], [], [], []
    for i in range(n):
        j = (i + 1) % n
        first, second = sites[4 * i + 3], sites[4 * j]
        # Assembly/group labels only pair sites within this tether.
        assert set(first) == set(second)
        k0, k1 = sorted(first)
        p0, p1, q0, q1 = first[k0], first[k1], second[k0], second[k1]
        d = sub(midpoint(q0, q1), midpoint(p0, p1))
        w = scale(sub(sub(q1, p1), sub(q0, p0)), 0.5)
        ds.append(d)
        shifts.append(dot(w, w))
        couplings.append(dot(midpoint(axes[i], axes[j]), d))
        assert abs(dot(d, w)) < TOL and abs(dot(d, d) + dot(w, w) - L**2) < TOL
        b, a = sites[4 * i + 2][".", "."], sites[4 * j + 1][".", "."]
        # Means of the two sign choices at each end, versus direct bond dots.
        right, left = [], []
        for p, q in ((p0, q0), (p1, q1)):
            assert all(
                abs(math.dist(x, y) - L) < TOL for x, y in ((b, p), (p, q), (q, a))
            )
            right.append(dot(sub(b, p), sub(q, p)))
            left.append(dot(sub(a, q), sub(p, q)))
        for axis, pair in ((axes[i], right), (axes[j], left)):
            assert abs(sum(pair) / 2 - (dot(w, w) / 2 - A * dot(axis, d))) < TOL
            cosines.extend(v / L**2 for v in pair)

    closure = tuple(
        sum(d[k] + (2 * A + DOUBLE) * u[k] for d, u in zip(ds, axes, strict=True))
        for k in range(3)
    )
    assert math.hypot(*closure) < TOL
    periodic, gap, _, bound = coefficients(n)
    mean_shift = sum(shifts) / n
    assert mean_shift + TOL >= H2 * gap
    assert sum(couplings) / n <= periodic * math.sqrt(L**2 - mean_shift) + TOL
    observed = sum(cosines) / len(cosines)
    assert abs(observed - (mean_shift / 2 - A * sum(couplings) / n) / L**2) < TOL
    assert max(cosines) + TOL >= observed >= bound - TOL
    print(
        f"Twisted triene: ring closes, odd transport; mean squared shift {mean_shift:.6f} Å², "
        f"mean cosine {observed:.6f}, maximum {max(cosines):.6f}, "
        f"smallest angle {math.degrees(math.acos(max(cosines))):.4f}°."
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--write", type=Path, help="save a table for rings with 3 to 32 alkene axes"
    )
    parser.add_argument(
        "--cif", type=Path, help="check the deposited two-block twisted triene file"
    )
    args = parser.parse_args()
    lines = [
        (
            "alkene_axes\tperiodic_half_sum_norm\tantiperiodic_gap\tlocal_angle_upper_deg"
            "\tclosed_angle_cosine_lower\tclosed_angle_upper_deg"
        )
    ]
    for n in range(3, 65):
        check_modes(n)
        verify_four_dimensional_equality(n)
        periodic, gap, local, closed = coefficients(n)
        assert closed >= local
        if n <= 32:
            lines.append(
                f"{n}\t{periodic:.9f}\t{gap:.9f}\t{math.degrees(math.acos(local)):.6f}"
                f"\t{closed:.9f}\t{math.degrees(math.acos(closed)):.6f}"
            )
    assert math.isclose(coefficients(3)[3], 0.25)
    assert coefficients(6)[3] > -1 / 3 > coefficients(7)[3]
    if args.write:
        args.write.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(
        "Both operator spectra and the sharp four-dimensional angle construction checked for n=3…64."
    )
    if args.cif:
        verify_cif(args.cif)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable validation assertions.")
    main()
