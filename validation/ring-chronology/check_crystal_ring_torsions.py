"""Replay nine crystallographic sugar rings, using Python 3 and NumPy.

Sucrose: Brown & Levy, doi:10.1107/S0567740873003353, via Cremer & Pople,
JACS 97 (1975), 1357, Table I, final three Cartesian columns in angstroms.
Source https://s3.smu.edu/dedman/catco/publications/pdf/JACS_97_1354_1975.pdf
SHA-256 4ecce6add596adc93ae8ece78a27af545e48f0eaa61cf541cf098c7624922b70.

Beta-cyclodextrin 10.41-hydrate: Seidel & Koleva, Acta Cryst. E65 (2009),
doi:10.1107/S160053680904865X, data block I. Each line below starts at the
endocyclic oxygen. Use --cif PATH to check the numerical subset, chemical
bonds, cell setting and site occupancies against e-65-o3162-sup1.cif from
https://www.ebi.ac.uk/europepmc/webservices/rest/PMC2971837/supplementaryFiles
The deposited CIF is identified by its SHA-256 below.

Signs use det(B-A,C-A,D-A) in the stated cyclic order. All perturbation
bounds concern rounding of printed atomic coordinates at fixed cell, not
statistical confidence limits for the refined structure.
"""

import argparse
import sys
from fractions import Fraction
from hashlib import sha256
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from projected_bond_lifts import lifts


SUCROSE = {
    "fructofuranose": ("O'2 C'2 C'3 C'4 C'5", [
        (0, 1.2111, -.0189), (1.1622, .4349, .1461), (.7425, -1.0012, -.2174),
        (-.7221, -1.0309, .2057), (-1.1826, .3861, -.1154),
    ]),
    "glucopyranose": ("O5 C1 C2 C3 C4 C5", [
        (0, 1.3839, .1976), (1.1997, .7624, -.2106), (1.2356, -.7040, .2393),
        (.0110, -1.4564, -.2550), (-1.2300, -.7208, .2420), (-1.2164, .7350, -.2133),
    ]),
}
CIF_HASH = "8b4a6b05d6c9e752c793be19e1d432758f8911a3ba560c1e425e90d82a2a06b9"
# Ordered fractional coordinates; one line per ring, three numbers per atom.
CD_FRACTIONAL = """
0.59435 0.59993 0.05896 0.54900 0.5510 0.10087 0.47733 0.5308 0.02720 0.48101 0.4415 -0.05196 0.53467 0.4933 -0.08968 0.60351 0.5095 -0.00976
0.70256 0.41357 0.38138 0.68164 0.2994 0.41849 0.60300 0.2877 0.38360 0.57234 0.2998 0.27719 0.60044 0.4254 0.24549 0.67885 0.4133 0.28019
0.87332 0.03010 0.53239 0.85802 -0.1031 0.49974 0.78611 -0.1431 0.49470 0.73386 -0.0454 0.43193 0.75377 0.0987 0.46217 0.82787 0.1293 0.47187
0.99620 -0.15637 0.31140 0.97083 -0.2731 0.25883 0.94960 -0.3762 0.31866 0.89510 -0.3156 0.35013 0.91912 -0.1811 0.39884 0.94635 -0.0876 0.34095
0.91996 -0.15919 -0.05281 0.86255 -0.2313 -0.11112 0.85543 -0.3653 -0.06681 0.85369 -0.3433 0.03141 0.91664 -0.2633 0.08818 0.91743 -0.1305 0.03929
0.73057 0.07842 -0.32427 0.66024 0.0500 -0.34856 0.64881 -0.1005 -0.34219 0.68954 -0.1496 -0.24365 0.76454 -0.1134 -0.22174 0.77121 0.0386 -0.22966
0.58413 0.46343 -0.27119 0.52490 0.4371 -0.24926 0.48255 0.3247 -0.31085 0.52559 0.1989 -0.29771 0.59077 0.2293 -0.31679 0.62916 0.3508 -0.26224
""".strip().splitlines()


def ring_labels(k):
    return [f"O{4 + 5*k}"] + [f"C{6*k + i}" for i in range(1, 6)]


def check_cif(path):
    raw = path.read_bytes()
    assert sha256(raw).hexdigest() == CIF_HASH
    rows = [line.split() for line in raw.decode().splitlines()]
    cell = {r[0]: r[1].split("(")[0] for r in rows if len(r) == 2 and r[0].startswith("_cell_")}
    assert [float(cell["_cell_length_" + k]) for k in "abc"] == [20.8353, 9.93970, 15.2043]
    assert [float(cell["_cell_angle_" + k]) for k in ["alpha", "beta", "gamma"]] == [90, 110.630, 90]
    sites = {r[1]: r for r in rows if len(r) == 12 and r[0] in ("O", "C")}
    bonds = {frozenset(r[:2]) for r in rows if len(r) == 5 and r[2] == "." and r[4] == "?"}
    for k, coordinates in enumerate(CD_FRACTIONAL):
        labels = ring_labels(k)
        assert all(frozenset(pair) in bonds for pair in zip(labels, labels[1:] + labels[:1]))
        assert all(sites[label][9] == "1" for label in labels)
        assert [v.split("(")[0] for label in labels for v in sites[label][2:5]] == coordinates.split()


def report(name, labels, points, error, expected_word):
    n = len(points)
    edges = np.roll(points, -1, axis=0) - points
    assert all(1.30 < length < 1.65 for length in np.linalg.norm(edges, axis=1))
    # An oriented area vector supplies one fixed projection witness.
    normal = np.cross(points - points[0], edges).sum(axis=0)
    normal /= np.linalg.norm(normal)
    dets, supports = [], []
    d = 2 * error  # maximum displacement of a difference of two points
    for i, a in enumerate(points):
        u, v, w = [points[(i + j) % n] - a for j in (1, 2, 3)]
        U, V, W = map(np.linalg.norm, (u, v, w))
        det = np.dot(np.cross(u, v), w)
        # Multilinearity and Hadamard bound for the seven perturbation terms.
        assert abs(det) > d*(U*V + U*W + V*W) + d*d*(U + V + W) + d**3
        dets.append(det)
        for j in range(2, n):
            q = points[(i + j) % n] - a
            support = np.dot(normal, np.cross(u, q))
            assert support > d*(U + np.linalg.norm(q)) + d*d
            supports.append(support)
    word = "".join("+" if x > 0 else "-" for x in dets)
    changes = sum(a != b for a, b in zip(word, word[1:] + word[:1]))
    assert word == expected_word, (name, word, expected_word)
    print(f"{name:16s} {labels:25s} {word:6s} {changes} "
          f"{min(map(abs, dets)):.5f} {min(supports):.5f}")


def check_sucrose_depths(name, coordinates, first_sign):
    xyz = [tuple(Fraction(str(x)) for x in row) for row in coordinates]
    xy = [row[:2] for row in xyz]
    measured = tuple(z - xyz[0][2] for _, _, z in xyz)
    bonds = []
    for i, point in enumerate(xyz):
        j = (i + 1) % len(xyz)
        bonds.append((i, j, sum((a - b)**2 for a, b in zip(point, xyz[j]))))
    assert set(lifts(xy, bonds)) == {measured, tuple(-z for z in measured)}
    reading = {"sites": [0, 1, 2, 3], "sign": first_sign}
    assert list(lifts(xy, bonds, [reading])) == [measured]
    print(f"{name}: two exact depth assignments, first quartet selects the published depths relative to the ring oxygen.")


def main():
    if not __debug__:
        raise SystemExit("This validation requires Python assertions. Run without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cif", type=Path)
    args = parser.parse_args()
    if args.cif:
        check_cif(args.cif)
    print("ring             sites                     word   changes min|det|/Å³ min support/Å²")
    for name, expected in (("fructofuranose", "-+-++"), ("glucopyranose", "+-+-+-")):
        labels, points = SUCROSE[name]
        report(name, labels, np.array(points), np.sqrt(3)*0.00005, expected)
    beta = np.deg2rad(110.630)
    cell = np.array([[20.8353, 0, 0], [0, 9.93970, 0],
                     [15.2043*np.cos(beta), 0, 15.2043*np.sin(beta)]])
    assert np.linalg.det(cell) > 0
    for k, line in enumerate(CD_FRACTIONAL):
        fractional = np.array(line.split(), dtype=float).reshape(6, 3)
        # Finest lower bounds on printed precision per axis: 5, 4, 5 decimals.
        error = .000005*20.8353 + .00005*9.93970 + .000005*15.2043
        report(f"cyclodextrin {k+1}", " ".join(ring_labels(k)), fractional @ cell, error, "+-+-+-")
    for name, sign in (("fructofuranose", "-"), ("glucopyranose", "+")):
        check_sucrose_depths(name, SUCROSE[name][1], sign)


if __name__ == "__main__":
    main()
