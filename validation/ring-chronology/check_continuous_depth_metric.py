"""Exact continuous-depth reconstruction from a registered projection of unknown scale.

Run with Python and NumPy (used by the existing sucrose table import). Supply the
deposited beta-cyclodextrin CIF via --cif. This is a withheld-coordinate replay:
the projection and the spatial distances are both formed from the same printed
structure. Distances include nonbonded pairs. No experimental independence is
assumed. Rational square roots suffice for these fixtures, not for arbitrary
rational distance inputs.
"""

import argparse
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, permutations, product
from math import isqrt
from pathlib import Path

from check_crystal_ring_torsions import CIF_HASH, SUCROSE

DEFAULT_CIF = Path(__file__).resolve().parents[2] / "tmp/configuration-lift/crystals/cd.cif"
GLUCAN_DIR = Path(__file__).resolve().parents[2] / "docs/papers/data/glucan-ring-motion"
GLUCAN_HASHES = {
    "linear-12.sdf": "313bea40c0af9149d99ddb4eeb546750b637a3af92caa7ea518193b28f348dfc",
    "branched-12.sdf": "5b53c41816724c9fe9078bf2c61441aa1990fbe5d7308c51d4edf0e881561d89",
}


def root(value):
    if value < 0:
        raise ValueError("negative squared quantity")
    result = Q(isqrt(value.numerator), isqrt(value.denominator))
    if result*result != value:
        raise NotImplementedError("this exact replay requires a rational root")
    return result


def gram(edges):
    a, b, c = map(Q, edges)  # squared distances 01, 02, 12
    return a, (a+b-c)/2, b


def determinant(matrix):
    a, b, c = matrix
    return a*c-b*b


def seed(projected, spatial):
    g, k = gram(projected), gram(spatial)
    det_g = determinant(g)
    if g[0] <= 0 or det_g <= 0:
        raise ValueError("projected anchor triangle must be noncollinear")
    if k[0] <= 0 or determinant(k) <= 0:
        raise ValueError("positive scale requires a positive definite spatial Gram matrix")
    trace = k[0]*g[2] + k[2]*g[0] - 2*k[1]*g[1]
    scale = (trace - root(trace**2 - 4*det_g*determinant(k))) / (2*det_g)
    a, b, c = (v - scale*w for v, w in zip(k, g))
    if scale <= 0 or min(a, c) < 0 or a*c != b*b:
        raise ValueError("invalid positive-scale, rank-at-most-one depth solution")
    if a:
        u = root(a)
        return scale, [0, u, b/u]
    return scale, [0, 0, root(c)]


def reconstruct(n, projected, spatial):
    """Distances are accessed by index. Read exactly 3 + 2(n-3) distinct spatial pairs."""
    pairs = ((0, 1), (0, 2), (1, 2))
    scale, h = seed([projected(*p) for p in pairs], [spatial(*p) for p in pairs])
    other = 1 if h[1] or not h[2] else 2
    for i in range(3, n):
        from_zero = spatial(0, i) - scale*projected(0, i)
        from_other = spatial(other, i) - scale*projected(other, i)
        if min(from_zero, from_other) < 0:
            raise ValueError("negative residual squared depth")
        if h[other]:
            value = (from_zero - from_other + h[other]**2) / (2*h[other])
        else:
            # Until the first nonzero height appears, all earlier heights are zero.
            # Its positive square root fixes the same global reflection gauge.
            value = root(from_zero)
        if value**2 != from_zero or (value-h[other])**2 != from_other:
            raise ValueError("distances to the two depth anchors are inconsistent")
        h.append(value)
        if not h[other] and value:
            other = i
    return scale, tuple(h)


def exercise(points, projected, spatial, depths, expected_scale):
    used = set()

    def observed(i, j):
        assert (i, j) not in used
        used.add((i, j))
        return spatial(i, j)

    scale, h = reconstruct(len(points), projected, observed)
    depth = tuple(z-depths[0] for z in depths)
    assert scale == expected_scale and h in (depth, tuple(-z for z in depth))
    assert len(used) == 2*len(points)-3
    # Check every remaining pair, whose spatial distance was withheld from reconstruction.
    for i, j in combinations(range(len(points)), 2):
        assert scale*projected(i, j) + (h[i]-h[j])**2 == spatial(i, j)
    return scale, h


def euclidean(xyz, template_ratio):
    def distance(i, j, dimension):
        return sum((x-y)**2 for x, y in zip(xyz[i][:dimension], xyz[j][:dimension]))

    return exercise(xyz, lambda i, j: template_ratio**2*distance(i, j, 2),
                    lambda i, j: distance(i, j, 3), [p[2] for p in xyz], 1/template_ratio**2)


def synthetic():
    xy = [(Q(i, 4), Q(i*i+i, 7)) for i in range(7)]
    count = 0
    for initial in product((Q(-2, 3), Q(1, 7), Q(11, 5)), repeat=3):
        for order in permutations(range(3)):
            z = [*initial, Q(2, 17), Q(0), Q(-8, 3), Q(7, 2)]
            xyz = [(*xy[i], z[i]) for i in (*order, 3, 4, 5, 6)]
            euclidean(xyz, Q(count+1, 19))
            count += 1
    euclidean([(*p, Q(5, 9)) for p in xy], Q(3, 5))
    # G = I; K = diag(6,2) has two positive generalized eigenvalues.
    # The larger gives a negative residual, while the smaller is valid.
    assert seed([1, 1, 2], [6, 2, 8]) == (2, [0, 2, 0])
    assert seed([1, 1, 2], [2, 2, 4]) == (2, [0, 0, 0])
    for projected, spatial in (([1, 4, 1], [2, 3, 5]), ([1, 1, 2], [1, 4, 1]),
                               ([1, 1, 2], [1, 1, 5]), ([0, 1, 1], [1, 1, 2])):
        try:
            seed(projected, spatial)
        except ValueError:
            continue
        raise AssertionError("accepted a degenerate or indefinite metric")
    for bad in (Q(-1), Q(4)):
        try:
            reconstruct(4, lambda i, j: Q(1), lambda i, j, bad=bad: bad if (i, j) == (1, 3) else Q(1))
        except ValueError:
            continue
        raise AssertionError("accepted inconsistent depth anchors")
    print(f"{count} rational synthetic poses and permutations plus a fully flat pose; "
          "collinear, indefinite, zero-scale and inconsistent-anchor controls passed.")


def cyclodextrin(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == CIF_HASH
    rows = [line.split() for line in raw.decode().splitlines()]
    sites = {r[1]: r for r in rows if len(r) == 12 and r[0] in ("C", "O")}
    # Follow the bonded host starting at C1, omitting the minor disorder sites,
    # hydrate water, and all hydrogens. All selected bonds use identity symmetry.
    bonds = [(r[0], r[1]) for r in rows if len(r) == 5 and r[2] == "." and r[4] == "?"
             and r[0] in sites and r[1] in sites and "'" not in r[0]+r[1]]
    names = ["C1"]
    for label in names:
        for a, b in bonds:
            if label in (a, b):
                neighbour = b if label == a else a
                if neighbour not in names:
                    names.append(neighbour)
    assert len(names) == 77 and sum(sites[n][0] == "C" for n in names) == 42
    assert {n: sites[n][9] for n in names if sites[n][9] != "1"} == {"C6":"0.917(5)", "O5":"0.917(5)"}
    cell = {r[0]: Q(r[1].split("(")[0]) for r in rows if len(r) == 2 and
            r[0] in {"_cell_" + p for p in ("length_a", "length_b", "length_c", "angle_alpha",
                                            "angle_beta", "angle_gamma")}}
    assert [cell["_cell_angle_"+p] for p in ("alpha", "beta", "gamma")] == [90, Q("110.630"), 90]
    xyz = [tuple(Q(x.split("(")[0])*cell["_cell_length_"+axis]
                 for x, axis in zip(sites[name][2:5], "abc")) for name in names]
    # In monoclinic coordinates a,c span the image plane; b is the depth axis.
    # Squared distances in BOTH metrics are affine in t = cos(beta). Verify
    # the same reconstruction at two rational t. Every pair identity therefore
    # holds at the actual deposited angle, without rounding cos(beta). For
    # |t|<1 the planar metric stays positive definite, hence scale is unique.
    def replay(t):
        def planar(i, j):
            dx, _, dz = (a-b for a, b in zip(xyz[i], xyz[j]))
            return dx**2 + dz**2 + 2*t*dx*dz

        def spatial(i, j):
            dx, dy, dz = (a-b for a, b in zip(xyz[i], xyz[j]))
            return dx**2 + dy**2 + dz**2 + 2*t*dx*dz

        return exercise(xyz, lambda i, j: Q(4, 9)*planar(i, j), spatial,
                        [p[1] for p in xyz], Q(9, 4))

    assert replay(Q(0)) == replay(Q(1, 2))
    print(f"β-cyclodextrin: 42 C + 35 O, major C6/O5 disorder component; anchors {names[:3]}. "
          f"151 spatial pairs supplied, all 2,926 pairs checked, {len({p[1] for p in xyz})} distinct depths. "
          "Recovered scale 9/4; exact metric identity at the deposited β=110.630°.")


def glucans(directory):
    # METHODS.md in the source directory documents both constructed 12-mers:
    # RDKit 2025.09.6, ETKDGv3 seed 2731, followed by MMFF94 optimization.
    for name, digest in GLUCAN_HASHES.items():
        raw = (directory / name).read_bytes()
        assert sha256(raw).hexdigest() == digest
        lines = raw.decode("ascii").splitlines()
        assert "V2000" in lines[3] and lines.count("$$$$") == 1
        atom_count = int(lines[3][:3])
        atoms = lines[4:4+atom_count]
        elements = [row[31:34].strip() for row in atoms]
        assert (atom_count, elements.count("C"), elements.count("O"), elements.count("H")) == (255, 72, 61, 122)
        xyz = [tuple(Q(row[k:k+10].strip()) for k in (0, 10, 20)) for row in atoms]
        heavy = [p for p, element in zip(xyz, elements, strict=True) if element != "H"]
        print(f"Synthetic {name} (ETKDGv3/MMFF94 seed 2731), SHA-256 {digest}")
        for composition, points in (("72 C + 61 O", heavy), ("72 C + 61 O + 122 H", xyz)):
            euclidean(points, Q(2, 3))
            n = len(points)
            print(f"  {composition}: {len({p[2] for p in points})} distinct depths; "
                  f"{2*n-3} spatial pairs supplied, all {n*(n-1)//2} checked, recovered scale 9/4.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cif", type=Path, default=DEFAULT_CIF)
    parser.add_argument("--glucan-dir", type=Path, default=GLUCAN_DIR)
    args = parser.parse_args()
    synthetic()
    for name, (_, coordinates) in SUCROSE.items():
        xyz = [tuple(Q(str(value)) for value in point) for point in coordinates]
        euclidean(xyz, Q(2, 3))
        n = len(xyz)
        print(f"Sucrose {name}: {n} carbon/oxygen sites, {len({p[2] for p in xyz})} distinct depths; "
              f"{2*n-3} spatial pairs supplied, all {n*(n-1)//2} checked, recovered scale 9/4.")
    cyclodextrin(args.cif)
    glucans(args.glucan_dir)
    print("Withheld-depth exercise: projected shape and spatial distances derive from the same printed coordinates.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the validation assertions.")
    main()
