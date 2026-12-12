#!/usr/bin/env python3
"""Replay a cyclotridecene projection with one variable remote bond. Requires RDKit."""

from collections import Counter
from fractions import Fraction
from itertools import accumulate, combinations, combinations_with_replacement, product
from math import acos, degrees, dist, sqrt
from pathlib import Path
import sys

from rdkit import Chem, rdBase
from rdkit.Chem import rdCIPLabeler

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from projected_bond_lifts import lifts


# All input coordinates and depth steps use millångströms. Edge i joins i to i+1 modulo 13.
POINTS = ((-670, 0), (670, 0), (1420, 0), (1604, 1430), (2382, 2267),
          (2416, 3735), (996, 4283), (399, 4604), (-1110, 4353), (-1404, 2855),
          (-2210, 2378), (-1391, 1392), (-1420, 0))
STEPS = (0, 1300, 512, 1017, 428, 149, 1372, 17, 126, 1210, 834, 635, 1300)
# One geometrically representative member of each supported class.
WITNESSES = {
    115: {"E": (0, 0, 1300, 1812, 795, 1223, 1338, -34, -17, 109, -1101, -1935, -1300)},
    149: {"E": (0, 0, 1300, 1812, 795, 1223, 1372, 0, -17, 109, -1101, -1935, -1300),
          "Z": (0, 0, 1300, 1812, 795, 1223, 1372, 0, 17, -109, 1101, 1935, 1300)},
    183: {"Z": (0, 0, 1300, 1812, 795, 1223, 1406, 34, 17, -109, 1101, 1935, 1300)},
}
EXPECTED_PAIRS = {115: {"E": 1}, 149: {"E": 1, "Z": 2}, 183: {"Z": 4}}
N = len(POINTS)


def orient(a, b, p):
    return (b[0]-a[0])*(p[1]-a[1]) - (b[1]-a[1])*(p[0]-a[0])


def intersects(a, b, c, d):
    for axis in (0, 1):
        if max(min(a[axis], b[axis]), min(c[axis], d[axis])) > min(
            max(a[axis], b[axis]), max(c[axis], d[axis])
        ):
            return False
    return orient(a, b, c)*orient(a, b, d) <= 0 and orient(c, d, a)*orient(c, d, b) <= 0


def check_perimeter():
    assert len(set(POINTS)) == N
    for i, j in combinations(range(N), 2):
        if j-i not in (1, N-1):
            assert not intersects(POINTS[i], POINTS[(i+1) % N], POINTS[j], POINTS[(j+1) % N])
    for i, b in enumerate(POINTS):
        a, c = POINTS[i-1], POINTS[(i+1) % N]
        if orient(a, b, c) == 0:
            # Adjacent collinear projected edges may share only b.
            assert sum((x-y)*(z-y) for x, y, z in zip(a, b, c)) < 0


def sign_words():
    # Fix the nonzero step 1 positive to quotient global depth reflection.
    for tail in product((-1, 1), repeat=N-2):
        yield (0, 1, *tail)


def check_small_changes():
    # Vary the common steps 7 and 8 by epsilon, and step 5 by k*epsilon.
    base = list(STEPS)
    base[7], base[8] = 0, 109
    for k, expected, first_root in ((-2, {"E": 1}, 1), (0, {"E": 1, "Z": 2}, 2),
                                    (2, {"Z": 2}, 6)):
        counts = Counter()
        roots = []
        for s in sign_words():
            constant = sum(a*b for a, b in zip(s, base))
            slope = k*s[5] + s[7] + s[8]
            if slope:
                root = Fraction(-constant, slope)
                if root > 0:
                    roots.append(root)
            elif constant == 0:
                counts["E" if s[-1] == 1 else "Z"] += 1
        assert counts == expected and min(roots) == first_root
        print(f"0 < epsilon < 1 mÅ, k={k:+}: {dict(counts)} reflection pairs")


def rdkit_descriptor(xyz):
    mol = Chem.MolFromSmiles("C1=C" + "C"*(N-2) + "1")
    conf = Chem.Conformer(N)
    conf.Set3D(True)
    for i, point in enumerate(xyz):
        conf.SetAtomPosition(i, tuple(c/1000 for c in point))
    mol.AddConformer(conf)
    axis = mol.GetBondBetweenAtoms(0, 1)
    assert axis.GetStereo() == Chem.BondStereo.STEREONONE
    Chem.AssignStereochemistryFrom3D(mol, replaceExistingTags=True)
    if axis.HasProp("_CIPCode"):
        axis.ClearProp("_CIPCode")
    rdCIPLabeler.AssignCIPLabels(mol)
    return axis.GetProp("_CIPCode")


def metrics(heights):
    xyz = [(*p, z) for p, z in zip(POINTS, heights)]
    lengths = [dist(p, xyz[(i+1) % N])/1000 for i, p in enumerate(xyz)]
    angles = []
    for i, b in enumerate(xyz):
        a, c = xyz[i-1], xyz[(i+1) % N]
        dot = sum((x-y)*(z-y) for x, y, z in zip(a, b, c))
        angles.append(degrees(acos(dot/(dist(a, b)*dist(b, c)))))
    closest = min(dist(xyz[i], xyz[j])/1000 for i, j in combinations(range(N), 2)
                  if min(j-i, N-(j-i)) >= 3)
    assert lengths[0] == 1.34 and lengths[1] == lengths[-1] == sqrt(750**2 + 1300**2)/1000
    assert all(119.9 < angle < 120.1 for angle in angles[:2])
    saturated = lengths[2:-1]
    assert min(saturated) > 1.525 and max(saturated) < 1.534
    assert min(angles[2:]) > 109 and max(angles[2:]) < 112
    assert closest >= 2.84
    return (rdkit_descriptor(xyz), f"remote {lengths[5]:.9f} Å, sp3–sp3 "
            f"{min(saturated):.6f}–{max(saturated):.6f} Å, sp3 angles "
            f"{min(angles[2:]):.6f}–{max(angles[2:]):.6f}°, C=C–C {angles[0]:.6f}°, "
            f"minimum C···C (graph distance ≥3) {closest:.6f} Å")


def check_partition_reduction():
    cases = 0
    for size in range(2, 7):
        # L, A, B, R project to the baseline, then return to L above it.
        points = [(0, 0), (1, 0), (2, 0), (3, 0)]
        for i in range(1, size):
            x = Fraction(3*(size-i), size)
            points.append((x, x*(3-x)))
        for weights in combinations_with_replacement(range(1, 5), size):
            total = sum(weights)
            steps = [total, 0, total] + [2*w for w in weights]
            bonds = []
            for i, (x, y) in enumerate(points):
                j = (i+1) % len(points)
                u, v = points[j]
                bonds.append((i, j, (x-u)**2 + (y-v)**2 + steps[i]**2))
            letters = {"Z" if (z[0]-z[1])*(z[3]-z[2]) > 0 else "E"
                       for z in lifts(points, bonds)}
            sums = {sum(subset) for k in range(size+1) for subset in combinations(weights, k)}
            assert letters == ({"E", "Z"} if total % 2 == 0 and total//2 in sums else {"E"})
            cases += 1
    print(f"{cases} partition instances have an E witness and admit Z exactly at equal partition.")


def check_instance(t):
    steps = list(STEPS)
    steps[5] = t
    edges = []
    for i, (x, y) in enumerate(POINTS):
        j = (i+1) % N
        u, v = POINTS[j]
        edges.append((i, j, (u-x)**2 + (v-y)**2 + steps[i]**2))
    representatives = set()
    for signs in sign_words():
        heights = tuple(accumulate((s*a for s, a in zip(signs, steps)), initial=0))
        if heights[-1] == 0:
            representatives.add(heights[:-1])
    reflected = {tuple(-v for v in h) for h in representatives}
    assert representatives.isdisjoint(reflected)
    assert set(lifts(POINTS, edges)) == representatives | reflected
    counts = Counter("Z" if h[-1] > 0 else "E" for h in representatives)
    assert counts == EXPECTED_PAIRS[t]
    print(f"step 5 = {t} mÅ: {dict(counts)} reflection pairs, {2*len(representatives)} anchored lifts")
    for desc, heights in WITNESSES[t].items():
        assert heights in representatives
        measured, report = metrics(heights)
        assert measured == desc
        print(f"  RDKit {measured}, {report}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("This validation requires Python assertions. Run without -O.")
    print(f"RDKit {rdBase.rdkitVersion}")
    check_perimeter()
    check_partition_reduction()
    for step in WITNESSES:
        check_instance(step)
    check_small_changes()
