"""Independent six-spin V6 ground-state calculation. Requires NumPy and SymPy.

Model and comparison points from J. Torrico and J. A. Plascak, arXiv:2011.12266v1,
Eq. (1), Figs. 2–3, https://arxiv.org/pdf/2011.12266v1 . Use S=σ/2, B in
energy units and site order 1A, 2A, 3A, 1B, 2B, 3B. No Lean data files needed.

python3 -B validation/check_v6_ground_phases.py --polynomials
python3 -B validation/check_v6_ground_phases.py --point 1 0.5 2 1.1 --svg map.svg
python3 -B validation/check_v6_ground_phases.py --zero-svg zero-field.svg

The operator, polynomial, isolation and ray checks use exact arithmetic.
The graphics and optional query also use floating-point arithmetic.
"""

import argparse
import itertools
import math
from decimal import Decimal
from pathlib import Path
from typing import TypeVar

import numpy as np
import sympy as sp

X, Y, Z, E = sp.symbols("x y z E")
HALF = sp.Rational(1, 2)
# (J2/J1, J3/J1, maximum B/J1 in Fig. 3)
CUTS = ((1, 0, 3), (HALF, sp.Rational(3, 10), 2.5), (1, 1, 4), (HALF, 2, 5.5))
CONIC_TIES = (
    (43, 24, 7),
    (58, 35, 16),
    (67, 39, 15),
    (95, 56, 23),
    (145, 77, 13),
    (149, 85, 29),
)
APEX_Z = (2 * sp.sqrt(85) - 13) / 19
APEX_Y = (5 * sp.sqrt(85) - 23) / 38
ZERO_CUT = sp.Rational(11, 20)
Scalar = TypeVar("Scalar", int, float, sp.Expr)


def require(test, message):
    if not test:
        raise ValueError(message)


def operators():
    """Construct the full 64-dimensional system from Pauli tensor products."""
    sx = sp.Matrix([[0, 1], [1, 0]])
    iy = sp.Matrix([[0, 1], [-1, 0]])  # i σy
    sz = sp.diag(1, -1)

    def tensor(op, sites):
        return sp.kronecker_product(
            *(op if i in sites else sp.eye(2) for i in range(6))
        )

    def edge(pair):
        return (tensor(sx, pair) - tensor(iy, pair) + tensor(sz, pair)) / 4

    pairs = {p: edge(p) for p in itertools.combinations(range(6), 2)}
    groups = [
        ((0, 1), (0, 2), (3, 4), (3, 5)),
        ((1, 2), (4, 5)),
        ((0, 4), (0, 5), (1, 3), (1, 5), (2, 3), (2, 4)),
    ]
    terms = [sum((pairs[p] for p in group), sp.zeros(64)) for group in groups]
    total = 9 * HALF * sp.eye(64) + 2 * sum(pairs.values(), sp.zeros(64))
    mz = sum((tensor(sz, [i]) for i in range(6)), sp.zeros(64)) / 2
    h = X * terms[0] + Y * terms[1] + Z * terms[2]
    require(h == h.T and h * mz == mz * h, "Hermiticity and M conservation")
    require(total == total.T and total * mz == mz * total, "spin block decomposition")
    return h, total, mz


def spectrum(h, total, mz):
    """Project onto each (M, S²) space and verify repetition of its polynomial."""
    polynomials = {}
    zero_m = {}
    for m in (0, 1, -1, 2, -2, 3, -3):
        indices = [i for i in range(64) if mz[i, i] == m]
        hm = h[indices, indices]
        dimension = 0
        for s in range(abs(m), 4):
            residual = total[indices, indices] - s * (s + 1) * sp.eye(len(indices))
            basis = sp.Matrix.hstack(*residual.nullspace())
            require(basis.cols == (5, 9, 5, 1)[s], "spin multiplicity")
            dimension += basis.cols
            restricted = (basis.T * basis).inv() * basis.T * hm * basis
            require(
                (hm * basis - basis * restricted).applyfunc(sp.expand).is_zero_matrix,
                "exchange must preserve the chosen spin subspace",
            )
            polynomial = restricted.charpoly(E).as_expr()
            if m == 0:
                polynomials[s] = polynomial
                # QR is used only for numerical plotting and query evaluation.
                orthogonal = np.linalg.qr(np.array(basis, float))[0]
                zero_m[s] = np.array(
                    [
                        orthogonal.T @ np.array(hm.diff(j), float) @ orthogonal
                        for j in (X, Y, Z)
                    ]
                )
            else:
                require(
                    sp.expand(polynomial - polynomials[s]) == 0,
                    "zero-field polynomial depends on M",
                )
        require(dimension == len(indices), "incomplete sector")
    return polynomials, zero_m


def lower_bound(p, energy, strict=False):
    """All roots real. Nonnegative coefficients of det(tI + H - energy) rule out t>0 roots."""
    signed = (-1) ** sp.degree(p, E) * p.subs(E, energy - E)
    coeffs = sp.Poly(signed, E).all_coeffs()
    return all(v >= 0 for v in coeffs) and (not strict or coeffs[-1] > 0)


# Each ray stores a rational lower bound for E0. ijk denotes (x,y,z)=(i,j,k).
BOUNDS = {
    "010": -3 * HALF,
    "012": -sp.Rational(16, 3),
    "113": -15 * HALF,
    "110": -3 * HALF,
    "100": -2,
    "103": -8,
    "001": -3,
}

# A triplet trial vector for each active E2 formula, listed on the 20 words
# of magnetization zero in increasing binary order. Overall sign is irrelevant.
TRIALS = [
    (
        (X - Y) / 2,
        ("010", "012", "113", "110"),
        (3 * X - 33 * Y - 33 * Z) / 32,
        [9, -1, -13, 8, -1, 8, -13, -1, -1, 5, 5, -1, -1, -13, 8, -1, 8, -13, -1, 9],
    ),
    (
        (Y - X) / 2,
        ("100", "103", "113", "110"),
        -10 * X / 7 + Y / 2 - Z,
        [2, -2, 1, 1, -2, 1, 1, -2, -2, 2, 2, -2, -2, 1, 1, -2, 1, 1, -2, 2],
    ),
    (
        X + Y / 2 - Z / 2,
        ("001", "103", "113", "012"),
        X + Y / 2 - 11 * Z / 6,
        [9, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, -1, 9],
    ),
]


def certify_widths(h, total, mz, polynomials):
    """Check the seven-ray bounds for x,y,z >= 0.

    E2 is the minimum of the three listed forms. On each chamber with a
    given active form all lower-bound tests below extend by positive sums
    (a minimum eigenvalue is concave and positively homogeneous). The trial
    expectation is linear. Rays cover the chambers by the decompositions

    A (y>=x, z<=x+2y): u*113+(x-u)*110+v*012+(y-x-v)*010,
       with u=min(x,z/3), v=(z-3u)/2.
    B (x>=y, z<=3x): u*113+(y-u)*110+v*103+(x-y-v)*100,
       with u=min(y,z/3), v=z/3-u.
    C (z>=max(3x,x+2y)): start from the same (x,y) at the A or B ceiling
       and add the excess along 001.
    """
    lines = [trial[0] for trial in TRIALS]
    roots = lines + [lines[0] + Z, lines[1] + Z]
    require(sp.expand(polynomials[2] - sp.prod(E - r for r in roots)) == 0, "quintets")
    e3 = X + Y / 2 + 3 * Z / 2
    require(sp.expand(polynomials[3] - E + e3) == 0, "septet")
    indices = [i for i in range(64) if mz[i, i] == 0]
    for e2, rays, upper, entries in TRIALS:
        v = sp.Matrix(entries)
        require(total[indices, indices] * v == 2 * v, "invalid triplet witness")
        require(
            sp.expand(v.dot(h[indices, indices] * v) / v.dot(v) - upper) == 0,
            "wrong trial energy",
        )
        for key in rays:
            values = dict(zip((X, Y, Z), map(int, key), strict=True))
            e = e2.subs(values)
            require(e == min(f.subs(values) for f in lines), "wrong active line")
            require(
                lower_bound(polynomials[0].subs(values), BOUNDS[key]), "singlet bound"
            )
            require(
                lower_bound(
                    polynomials[1].subs(values), (2 * e2 - e3 + Z / 6).subs(values)
                ),
                "upper plateau width",
            )
            norm = sp.Integer(sum(values.values()))
            require(
                BOUNDS[key] - 2 * upper.subs(values) + e >= norm / 16, "first curvature"
            )
            require(e - upper.subs(values) >= 13 * norm / 28, "middle field")
    print("Seven rays verified. For L=x+y+z and x,y,z>=0 the adjacent crossing fields")
    print("satisfy B12 >= 13L/28, B12-B01 >= L/16 and B23-B12 >= z/6.")


def isolate_cuts(polynomials):
    """Obtain rigorous enclosures of the lowest energy of each spin."""
    points = []
    for panel, (y, z, _) in zip("abcd", CUTS, strict=True):
        p = [poly.subs({X: 1, Y: y, Z: z}) for poly in polynomials.values()]
        intervals = [sp.Poly(q, E).intervals(eps=sp.Rational(1, 10**14))[0] for q in p]
        fields = []
        for ((a, b), _), ((c, d), _) in itertools.pairwise(intervals):
            lo, hi = c - b, d - a
            require(hi - lo < sp.Rational(1, 10**12), "field isolation")
            fields.append((lo + hi) / 2)
        if panel == "a":
            require(fields == [0, 3 * HALF, 3 * HALF], "coincident saturation fields")
            require(
                [m for _, m in intervals] == [4, 4, 4, 1], "crossing multiplicities"
            )
        if panel == "b":
            # At zero field Eq. (20) gives −(11 + √645)/20 < −9/5.
            require(
                -(11 + sp.sqrt(645)) / 20 < -sp.Rational(9, 5)
                and all(lower_bound(q, -sp.Rational(9, 5), True) for q in p),
                "Eq. (20) discrepancy",
            )
        if panel == "c":
            require(fields == [1, 2, 3], "uniform octahedron fields")
        if panel == "d":
            require(
                [q.subs(E, -sp.Rational(7, 4)) == 0 for q in p]
                == [False, True, False, False],
                "Eq. (24) must occur exclusively in the triplet sector",
            )
            require(
                p[1].diff(E).subs(E, -sp.Rational(7, 4)) != 0, "triplet multiplicity"
            )
            require(
                all(
                    abs(10**8 * f - t) < 1
                    for f, t in zip(
                        fields, (103160329, 339381963, 450000000), strict=True
                    )
                ),
                "panel d boundaries",
            )
        points.append([float(t) for t in fields])
        print(
            f"Fig. 2({panel})  y={y} z={z}  E_min by spin",
            *(f"{float((a + b) / 2):.9f}" for (a, b), _ in intervals),
        )
        print(
            "  Signed B01 B12 B23",
            *(f"{float(f):.9f}" for f in fields),
            "  multiplets per minimum",
            *(m for _, m in intervals),
        )
    return points


def shifted(x: Scalar, y: Scalar, z: Scalar, t: Scalar) -> tuple[Scalar, Scalar]:
    """Return 8P and 16Q at the doubled shift t = -2x-y-3z-2E."""
    d = z * (x - z)
    ell2 = 4 * y - x - 5 * z
    r4 = (t + 4 * z) ** 2 - 4 * ((x - y) ** 2 + y * z)
    p8 = (t + 4 * (x - z) + 2 * y) * r4 + 8 * d * (ell2 - t)
    q16 = (t + x + 2 * y + 3 * z) * p8 - 4 * d * r4
    return p8, q16


def zero_test(x: int, y: int, z: int) -> int:
    """Positive selects S=0, negative selects S=1 and zero means a tie."""
    require(x >= 0 and y >= 0 and z > 0, "zero-field test domain")
    if x < z:
        return 1
    if x == z:
        return max(0, y * (4 * z * z - (x - y) ** 2 - y * z))
    return shifted(x, y, z, max(0, 4 * y - x - 5 * z))[1]


def certify_zero_field(polynomials: dict[int, sp.Expr]) -> None:
    """Isolate the two sectors' real roots together to resolve coincident levels."""
    t = -2 * X - Y - 3 * Z - 2 * E
    sectors = []
    for spin, factor in enumerate(shifted(X, Y, Z, t)):
        # The two characteristic polynomials have degrees 5 and 9.
        p = sp.Poly(512 * polynomials[spin], X, Y, Z, E, domain=sp.ZZ)
        require(
            p.rem(sp.Poly(factor, X, Y, Z, E, domain=sp.ZZ)).is_zero,
            f"shifted determinant missing from S={spin}",
        )
        sectors.append(p)
    grid = [
        q
        for q in itertools.product(range(10), range(10), range(1, 10))
        if math.gcd(*q) == 1
    ]
    require(len(grid) == 748, "primitive grid size")
    counts = {(0,): 0, (1,): 0, (0, 1): 0}
    for x, y, z in itertools.chain(grid, CONIC_TIES):
        pair = [p.eval({X: x, Y: y, Z: z}) for p in sectors]
        (lo, hi), indices = sp.polys.polytools.intervals(pair)[0]
        # The factorizations in certify_widths give the other sectors' minima.
        require(
            2 * hi < min(x - y, y - x, 2 * x + y - z, 2 * x + y + 3 * z),
            f"unresolved high-spin gap at {(x, y, z)}",
        )
        owners = tuple(sorted(indices))
        value = zero_test(x, y, z)
        expected = (0,) if value > 0 else (1,) if value < 0 else (0, 1)
        require(owners == expected, f"zero-field disagreement at {(x, y, z)}")
        if (x, y, z) in CONIC_TIES:
            common = (-x - 5 * y + 2 * z) * HALF
            require(
                owners == (0, 1)
                and 4 * y > x + 5 * z
                and 12 * y**2 - 12 * y * z + z**2 + 2 * x * z - 3 * x**2 == 0
                and lo <= common <= hi
                and all(p.eval(common) == 0 for p in pair),
                "conic ground level",
            )
        counts[owners] += 1
    print(
        f"Zero-field test agrees at {sum(counts.values())} exact points. "
        f"Singlet {counts[(0,)]}, triplet {counts[(1,)]}, ties {counts[(0, 1)]}."
    )


def zero_crossings() -> tuple[float, float]:
    """Isolate both crossings at y=11/20 on the active branches of Q."""
    ell2 = 4 * Y - 1 - 5 * Z
    conic = 12 * Y**2 - 12 * Y * Z + Z**2 + 2 * Z - 3
    rising = shifted(1, Y, Z, ell2)[1]
    falling = shifted(1, Y, Z, 0)[1]
    require(sp.rem(rising, conic, Y) == 0, "conic factor")
    apex = {Y: APEX_Y, Z: APEX_Z}
    for eq in (ell2, conic, falling):
        require(sp.simplify(eq.subs(apex)) == 0, "zero-field apex")
    switch = (4 * ZERO_CUT - 1) / 5

    def crossing(q: sp.Expr, lo: sp.Rational, hi: sp.Rational) -> float:
        poly = sp.Poly(q.subs(Y, ZERO_CUT), Z)
        roots = poly.intervals(inf=lo, sup=hi, eps=sp.Rational(1, 10**15))
        require(len(roots) == 1 and roots[0][1] == 1, "one simple crossing")
        (a, b), _ = roots[0]
        require(lo < a <= b < hi, "crossing must be interior")
        return float((a + b) / 2)

    start = crossing(rising, sp.S.Zero, switch)
    end = crossing(falling, switch, sp.S.One)
    require(
        zero_test(20, 11, 2) > 0 > zero_test(20, 11, 4) and zero_test(20, 11, 8) > 0,
        "singlet reentry",
    )
    print(
        f"At y/x=0.55 the triplet interval has endpoints z/x ≈ {start:.12f}, {end:.12f}."
    )
    return start, end


def minima(blocks, x, y, z):
    return np.stack(
        [
            np.linalg.eigvalsh(x * a + np.asarray(y)[..., None, None] * b + z * c)[
                ..., 0
            ]
            for a, b, c in blocks.values()
        ],
        axis=-1,
    )


def query(blocks, h, mz, x, y, z, field):
    # Normalize by homogeneity so changing energy units preserves the tie test.
    scale = max(abs(x), abs(y), abs(z), abs(field)) or 1.0
    x, y, z, field = (v / scale for v in (x, y, z, field))
    raw = minima(blocks, x, y, z)
    energies = raw - abs(field) * np.arange(4)
    actual = np.linalg.eigvalsh(
        np.array(h.subs({X: x, Y: y, Z: z}) - field * mz, float)
    )[0]
    tol = 1e-10
    require(abs(energies.min() - actual) <= tol, "full Hamiltonian mismatch")
    winners = np.flatnonzero(energies <= energies.min() + tol).tolist()
    # The normalized result is finite even when its scale exceeds float range.
    unit = Decimal.from_float(scale)
    energy = Decimal.from_float(float(actual)) * unit
    window = Decimal(str(tol)) * unit
    print(f"Numerical minimum {energy:.12g}, spin(s) within {window:.3g}: {winners}")


def simplify(points):
    """Reduce the polyline with a 0.04 px horizontal error limit at samples."""
    start, end = points[0], points[-1]
    if len(points) <= 2:
        return [start, end]
    interpolation = np.interp(points[:, 1], [start[1], end[1]], [start[0], end[0]])
    error = np.abs(points[:, 0] - interpolation)
    middle = int(np.argmax(error))
    if error[middle] < 0.04:
        return [start, end]
    return simplify(points[: middle + 1])[:-1] + simplify(points[middle:])


def diagram(blocks, points, path):
    """Plot the four cuts of Fig. 3. Every field slice is built from sector minima."""
    ink = "#17283b"
    palette = ["#f3d898", "#abdad1", "#12786f", "#293e62"]
    lines = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="1110" viewBox="0 0 1440 1110" role="img" aria-labelledby="title desc">',
        '<title id="title">Ground spin of the V₆ Heisenberg model</title>',
        '<desc id="desc">Four numerical sections at J3 divided by J1 equal to 0, 0.3, 1 and 2. As the field increases, spin 1 and 2 have finite intervals for positive J3. At zero intertriangle coupling the spin 2 interval collapses to a crossing.</desc>',
        '<rect width="1440" height="1110" fill="#fffefa"/>',
        '<g font-family="Lato, Arial, sans-serif" fill="#17283b">',
    ]

    def label(x, y, txt, size=18, anchor="start", extra=""):
        lines.append(
            f'<text x="{x:g}" y="{y:g}" font-size="{size}" text-anchor="{anchor}" {extra}>{txt}</text>'
        )

    def line(x1, y1, x2, y2, style):
        lines.append(f'<path d="M{x1:g} {y1:g}L{x2:g} {y2:g}" fill="none" {style}/>')

    def coords(pts):
        return " ".join(f"{x:.2f},{y:.2f}" for x, y in pts)

    label(
        72,
        45,
        "V₆    /    ISOTROPIC HEISENBERG MODEL",
        16,
        extra='letter-spacing="2.6" font-weight="bold" fill="#12786f"',
    )
    label(
        70,
        100,
        "Ground spin as the field increases",
        46,
        extra='font-family="Georgia, serif"',
    )
    for i, fill in enumerate(palette):
        x = 874 + 132 * i
        lines.append(
            f'<rect x="{x}" y="75" width="26" height="26" rx="3" fill="{fill}"/>'
        )
        label(x + 37, 96, f"S = {i}", 20, extra='font-weight="bold"')
    line(70, 131, 1370, 131, 'stroke="#bcbfba"')
    width, height = 555, 271
    # Positions avoid the marked reference fields and the tapering boundaries.
    labels = [
        [(1, 0.78, 0.43), (3, 2.31, 0.43)],
        [(0, 0.14, 0.97), (1, 0.80, 0.95), (2, 1.76, 0.95), (3, 2.2, 0.95)],
        [(0, 0.38, 0.66), (1, 1.44, 0.66), (2, 2.49, 0.66), (3, 3.5, 0.66)],
        [(0, 0.50, 0.95), (1, 2.25, 0.95), (2, 3.94, 0.95), (3, 4.97, 0.95)],
    ]
    for panel, (cut, fields) in enumerate(zip(CUTS, points, strict=True)):
        yref, z, xmax = map(float, cut)
        ox, oy = 105 + 704 * (panel % 2), 207 + 417 * (panel // 2)
        lines.append(f'<g transform="translate({ox} {oy})">')
        label(
            0,
            -25,
            f"({chr(97 + panel)})   J₃/J₁ = {z:g}",
            23,
            extra='font-weight="bold"',
        )
        label(width, -25, f"Cut at J₂/J₁ = {yref:g}", 18, "end", 'fill="#465971"')
        ys = np.linspace(1.5, 0, 1501)
        curves = np.diff(minima(blocks, 1, ys, z), axis=1)
        # At B>=0 the lowest member of each multiplet has M=S.
        # Clip the singlet interval when the triplet already starts lower.
        curves[:, 0] = np.maximum(curves[:, 0], 0)
        require(
            np.min(np.diff(curves, axis=1)) >= -1e-11, "non-monotone field intervals"
        )
        require(np.max(curves) <= xmax + 1e-11, "axis clips a transition")
        ypx = np.linspace(0, height, len(ys))
        boundaries = [[(0, 0), (0, height)]]
        for field in curves.T:
            boundaries.append(simplify(np.column_stack((width * field / xmax, ypx))))
        boundaries.append([(width, 0), (width, height)])
        for i, fill in enumerate(palette):
            if panel == 0 and i in (0, 2):
                continue
            region = boundaries[i] + boundaries[i + 1][::-1]
            lines.append(f'<polygon fill="{fill}" points="{coords(region)}"/>')
        for edge in boundaries[1:4] if panel else boundaries[2:3]:
            lines.append(
                f'<polyline stroke="{ink}" stroke-width="1.8" fill="none" points="{coords(edge)}"/>'
            )
        lines.append(
            f'<rect width="{width}" height="{height}" fill="none" stroke="{ink}" stroke-width="1.8"/>'
        )
        for y in (0, 0.5, 1, 1.5):
            py = height * (1 - y / 1.5)
            line(-6, py, 0, py, f'stroke="{ink}"')
            label(-14, py + 6, f"{y:g}", 17, "end")
        label(
            -62,
            height / 2,
            "J₂/J₁",
            20,
            "middle",
            f'transform="rotate(-90 -62 {height / 2})"',
        )
        step = 0.5 if xmax <= 3 else 1
        for x in sorted(set(np.arange(0, xmax, step)) | {xmax}):
            px = width * x / xmax
            line(px, height, px, height + 6, f'stroke="{ink}"')
            label(px, height + 26, f"{x:g}", 17, "middle")
        label(width / 2, height + 54, "B/J₁", 20, "middle")
        py = height * (1 - yref / 1.5)
        line(
            0,
            py,
            width,
            py,
            'stroke="#ffffff" stroke-width="2.5" stroke-dasharray="6 5" opacity=".85"',
        )
        line(
            0, py, width, py, 'stroke="#17283b" stroke-width="1" stroke-dasharray="6 5"'
        )
        positive = sorted({f for f in fields if f > 0})
        for b in positive:
            lines.append(
                f'<circle cx="{width * b / xmax:.3f}" cy="{py:.3f}" r="6" fill="#fffefa" stroke="#aa4118" stroke-width="3"/>'
            )
        for spin, x, y in labels[panel]:
            color = ink if spin < 2 else "#ffffff"
            label(
                width * x / xmax,
                height * (1 - y / 1.5) + 8,
                str(spin),
                26,
                "middle",
                f'fill="{color}" font-weight="bold"',
            )
        values = "   ·   ".join(f"{b:.5f}".rstrip("0").rstrip(".") for b in positive)
        label(0, height + 85, "Crossings along the cut", 18, extra='fill="#465971"')
        label(
            width, height + 85, values, 20, "end", 'font-weight="bold" fill="#97390f"'
        )
        lines.append("</g>")
    line(70, 1003, 1370, 1003, 'stroke="#bcbfba"')
    label(
        70,
        1039,
        "Colors identify the sector of lowest energy. Shared boundaries mark ties. For J₃ = 0, spins 0 and 1 tie at zero field",
        19,
    )
    label(
        70,
        1067,
        "and spins 1, 2 and 3 meet at saturation. Circles mark positive crossings at the parameters of Fig. 2 in arXiv:2011.12266v1.",
        19,
    )
    label(
        70,
        1093,
        "Numerical sections of Eq. (1) on the axes of Fig. 3. Each curve samples 1,501 coupling ratios. Exchanges and field are in units of J₁.",
        16,
        extra='fill="#465971"',
    )
    lines.extend(["</g>", "</svg>"])
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def boundary_points(blocks: dict[int, np.ndarray]) -> list[tuple[float, float]]:
    """Sample the conic and quartic separately, retaining their common endpoint."""
    turn = float(APEX_Z)
    left = [
        (z, z / 2 + math.sqrt((2 * z**2 - 2 * z + 3) / 12))
        for z in np.linspace(0, turn, 97)[:-1]
    ]
    points = left + [(turn, float(APEX_Y))]
    for z in np.linspace(turn, 1, 225)[1:-1]:
        lo, hi = 0.0, (1 + 5 * z) / 4
        require(
            shifted(1, lo, z, 0)[1] < 0 < shifted(1, hi, z, 0)[1],
            "quartic root bracket",
        )
        for _ in range(48):
            y = (lo + hi) / 2
            if shifted(1, y, z, 0)[1] < 0:
                lo = y
            else:
                hi = y
        points.append((z, (lo + hi) / 2))
    points.append((1.0, 0.0))
    for z, y in points:
        energies = minima(blocks, 1, y, z)
        require(
            abs(energies[0] - energies[1]) < 1e-10 and energies[0] < min(energies[2:]),
            f"plotted boundary at z={z}",
        )
        if 0 < z < 1:
            above = minima(blocks, 1, y + 0.01, z)
            below = minima(blocks, 1, max(0, y - 0.01), z)
            require(
                np.argmin(above) == 0 and np.argmin(below) == 1,
                f"plotted colors at z={z}",
            )
    return points


def zero_chart(
    points: list[tuple[float, float]], crossings: tuple[float, float]
) -> str:
    """Plot 0 ≤ z/x ≤ 1 and 0 ≤ y/x ≤ 0.8 in an 840 by 480 frame."""
    pts = " ".join(f"{840 * z:.3f},{480 - 600 * y:.3f}" for z, y in points)
    cut = 480 - 600 * float(ZERO_CUT)
    lines = [
        '<g transform="translate(130 184)">',
        '<rect width="840" height="480" fill="#f3d898"/>',
        f'<polygon points="0,480 {pts}" fill="#abdad1"/>',
    ]
    for i in range(11):
        x = 84 * i
        lines.append(f'<path d="M{x} 0v480" stroke="#fff" opacity=".45"/>')
        lines.append(f'<text x="{x}" y="509" text-anchor="middle">{i / 10:g}</text>')
    for i in range(9):
        y = 480 - 60 * i
        lines.append(f'<path d="M0 {y}h840" stroke="#fff" opacity=".45"/>')
        lines.append(f'<text x="-16" y="{y + 6}" text-anchor="end">{i / 10:g}</text>')
    lines.extend(
        [
            '<path d="M0 0H840V480H0" stroke="#17283b" stroke-width="1.5" fill="none"/>',
            '<path d="M0 0V480" stroke="#fffefa" stroke-width="6"/>',
            '<path d="M0 0V480" stroke="#17283b" stroke-width="3" stroke-dasharray="6 5"/>',
            f'<polyline points="{pts}" fill="none" stroke="#17283b" stroke-width="3"/>',
            '<circle cy="180" r="6" fill="#fffefa" stroke="#17283b" stroke-width="2"/>',
            '<circle cx="840" cy="480" r="4" fill="#17283b"/>',
            f'<path d="M0 {cut}H840" stroke="#97390f" stroke-width="2.5" stroke-dasharray="9 6"/>',
        ]
    )
    for z in crossings:
        lines.append(
            f'<circle cx="{840 * z:.2f}" cy="{cut}" r="7" fill="#fffefa" stroke="#97390f" stroke-width="3"/>'
        )
    lines.extend(
        [
            '<g text-anchor="middle">',
            '<text x="420" y="550" font-size="23">J₃/J₁</text>',
            '<text transform="translate(-69 240) rotate(-90)" font-size="23">J₂/J₁</text>',
            '<text x="640" y="252" font-size="29" font-weight="bold">Singlet  ·  S = 0</text>',
            '<text x="214" y="336" font-size="29" font-weight="bold">Triplet  ·  S = 1</text>',
            f'<path d="M{840 * float(APEX_Z):.3f} {480 - 600 * float(APEX_Y):.3f}V67" stroke="#17283b" stroke-width="1.5"/>',
            f'<text x="{840 * float(APEX_Z):.3f}" y="50" font-size="21" font-weight="bold">Maximum</text>',
            "</g>",
            '<text x="820" y="135" fill="#813511" font-weight="bold" text-anchor="end">J₂/J₁ = 0.55</text>',
            "</g>",
        ]
    )
    return "\n".join(lines)


def zero_diagram(
    blocks: dict[int, np.ndarray], crossings: tuple[float, float], path: Path
) -> None:
    """Write an accessible SVG of the reentrant zero-field cut."""
    chart = zero_chart(boundary_points(blocks), crossings)
    start, end = crossings
    svg = f"""<svg xmlns="http://www.w3.org/2000/svg" width="1440" height="880" viewBox="0 0 1440 880" role="img" aria-labelledby="title desc">
<title id="title">Singlet reentry at zero field in the V₆ Heisenberg model</title>
<desc id="desc">At J₂/J₁ = 0.55, the singlet wins for small positive J₃/J₁, the triplet wins between {start:.6f} and {end:.6f}, and the singlet returns above this interval. The sectors tie at the crossings and along the entire J₃ = 0 axis.</desc>
<rect width="1440" height="880" fill="#fffefa"/>
<g font-family="Lato, Arial, sans-serif" font-size="19" fill="#17283b">
<text x="72" y="45" font-size="16" fill="#12786f" font-weight="bold" letter-spacing="2.6">V₆    /    ISOTROPIC HEISENBERG MODEL</text>
<text x="70" y="105" font-family="Georgia, serif" font-size="46">The singlet returns at zero field</text>
<text x="1370" y="101" text-anchor="end" font-size="22" fill="#465971">B = 0   ·   J₁ &gt; 0</text>
<path d="M70 139H1370 M70 765H1370" stroke="#bcbfba"/>
{chart}
<g transform="translate(1025 184)">
<text y="17" font-size="16" font-weight="bold" letter-spacing="2.0" fill="#97390f">FOLLOW THE DASHED CUT</text>
<text y="64" font-family="Georgia, serif" font-size="32">J₂/J₁ = 0.55</text>
<text y="108">As J₃ increases from just above</text>
<text y="135">zero, the spin switches twice.</text>
<g font-size="21" font-weight="bold">
<text y="191">S = 0  →  1</text><text x="345" y="191" text-anchor="end">J₃/J₁ ≈ {start:.6f}</text>
<text y="229">S = 1  →  0</text><text x="345" y="229" text-anchor="end">J₃/J₁ ≈ {end:.6f}</text>
</g>
<path d="M0 266H345" stroke="#bcbfba"/>
<text y="309" font-size="16" font-weight="bold" letter-spacing="2.0" fill="#12786f">WHERE THE BRANCHES MEET</text>
<text y="352">The rising conic and descending</text>
<text y="379">quartic meet at the sharp peak.</text>
<g font-size="21" font-weight="bold">
<text y="430">J₃/J₁ = (2√85 − 13) / 19</text>
<text y="468">J₂/J₁ = (5√85 − 23) / 38</text>
</g>
<text y="513" fill="#465971">≈ ({float(APEX_Z):.6f}, {float(APEX_Y):.6f})</text>
</g>
<text x="70" y="806" font-size="20">Both spins tie on the solid curve and along the entire dashed left axis, where J₃ = 0 and the two triangles decouple.</text>
<text x="70" y="843" fill="#465971">The open circle marks the limit of the curve for positive J₃. The two outlined points mark the crossings on the horizontal cut.</text>
</g>
</svg>
"""
    path.write_text(svg, encoding="utf-8")


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument(
        "--polynomials",
        action="store_true",
        help="show exact det(E I − H) per spin multiplet",
    )
    parser.add_argument(
        "--point",
        nargs=4,
        type=float,
        metavar=("X", "Y", "Z", "B"),
        help="query a numerical coupling and field point",
    )
    parser.add_argument("--svg", type=Path, help="write four numerical phase slices")
    parser.add_argument(
        "--zero-svg", type=Path, help="write the zero-field reentry diagram"
    )
    options = parser.parse_args()
    h, total, mz = operators()
    p, blocks = spectrum(h, total, mz)
    print(
        "The 16 (S,M) blocks cover 64 states. Each spin polynomial repeats for every allowed M."
    )
    if options.polynomials:
        for s, polynomial in p.items():
            print(f"S={s}", sp.factor(polynomial))
    certify_widths(h, total, mz, p)
    certify_zero_field(p)
    crossings = zero_crossings()
    points = isolate_cuts(p)
    if options.point:
        if not np.isfinite(options.point).all():
            parser.error("point arguments must be finite")
        query(blocks, h, mz, *options.point)
    if options.svg:
        diagram(blocks, points, options.svg)
    if options.zero_svg:
        zero_diagram(blocks, crossings, options.zero_svg)


if __name__ == "__main__":
    main()
