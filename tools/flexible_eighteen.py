"""Prove joint realizability on an 18-ring with exact tetrahedral angles.

A floating-point inverse is only a hint. Every bound is checked with integers.
Input is a JSON object of trial coordinates and rotor half-tangents.
"""

import argparse
import json
from itertools import combinations, product
from math import isqrt
from pathlib import Path
from typing import NamedTuple

from flexible_six import SCALE, Interval, require

SITES = (0, 3, 4, 7, 8, 12, 15, 16)
N = 18
A, B = 154, 109
ONE = Interval(SCALE, SCALE)
SQRT3 = (3 * ONE).root()
EDGES = {tuple(sorted((i, (i + 1) % N))) for i in range(N)}
EDGES.update((i, N + j) for j, i in enumerate(SITES))


class Point(NamedTuple):
    """Cartesian box in pm, or dimensionless for a unit ray."""

    x: Interval
    y: Interval
    z: Interval

    def __add__(u, v):
        return Point(u.x + v.x, u.y + v.y, u.z + v.z)

    def __sub__(u, v):
        return Point(u.x - v.x, u.y - v.y, u.z - v.z)

    def __mul__(u, k):
        return Point(u.x * k, u.y * k, u.z * k)

    def __truediv__(u, k):
        return Point(u.x / k, u.y / k, u.z / k)

    def cross(u, v):
        return Point(
            u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x
        )

    def xyz(u):
        return tuple((a.lo + a.hi) / (2 * SCALE) for a in u)


def trial_inverse(jac):
    """Approximate scaled right inverse by J^T (JJ^T)^(-1)."""
    n = len(jac)
    rows = [
        [float(sum(x * y for x, y in zip(a, b, strict=True))) for b in jac]
        + [float(i == j) for j in range(n)]
        for i, a in enumerate(jac)
    ]
    for i in range(n):
        pivot = max(range(i, n), key=lambda j: abs(rows[j][i]))
        rows[i], rows[pivot] = rows[pivot], rows[i]
        require(rows[i][i] != 0, "singular trial Jacobian")
        rows[i] = [x / rows[i][i] for x in rows[i]]
        for j in range(n):
            if i != j:
                coeff = rows[j][i]
                rows[j] = [x - coeff * y for x, y in zip(rows[j], rows[i], strict=True)]
    cols = list(zip(*(row[n:] for row in rows), strict=True))
    return [
        [round(SCALE**2 * sum(x * y for x, y in zip(a, b, strict=True))) for b in cols]
        for a in zip(*jac, strict=True)
    ]


def enclose(xyz):
    """Certify a root in Y + R w, ||w||_infty <= 10^-5 pm^2."""
    require(
        len(xyz) == N
        and all(len(x) == 3 and all(type(v) is int for v in x) for x in xyz),
        "invalid centers",
    )
    jac = []
    residuals = []
    for step, factor in ((1, 3), (2, 8)):
        for i in range(N):
            j = (i + step) % N
            diff = [x - y for x, y in zip(xyz[i], xyz[j], strict=True)]
            residuals.append(3 * sum(d * d for d in diff) - factor * (SCALE * A) ** 2)
            row = [0] * (3 * N)
            for k, d in enumerate(diff):
                row[3 * i + k], row[3 * j + k] = 6 * d, -6 * d
            jac.append(row)
    require(
        max(map(abs, residuals)) * 10**6 <= SCALE**2, "trial point too far from closure"
    )
    r = trial_inverse(jac)
    norm = max(sum(map(abs, row)) for row in r)
    require(2 * norm <= SCALE, "large right inverse")
    for i, row in enumerate(jac):
        product_row = [0] * len(jac)
        for k, x in enumerate(row):
            if x:
                for j, y in enumerate(r[k]):
                    product_row[j] += x * y
        product_row[i] -= SCALE**2
        require(sum(map(abs, product_row)) * 1000 <= SCALE**2, "poor right inverse")
    # 0.1 + 0.001 + 36*(1/2)^2*10^-5 < 1 for the invariant ball.
    # 0.001 + 72*(1/2)^2*10^-5 < 1 for the contraction and full rank.
    rad = (norm + 10**5 - 1) // 10**5
    return [Point(*(Interval(v - rad, v + rad) for v in row)) for row in xyz]


def methyl(p, m, h, tangent):
    """Tetrahedral methyl C and its H trio. Parameter is tan(phase/2)."""
    require(type(tangent) is int, "invalid half-angle tangent")
    t = Interval(tangent, tangent)
    c = (1 - t * t) / (1 + t * t)
    s = (2 * t) / (1 + t * t)
    center = p + m * A
    x = (h + m / 3) * c + m.cross(h) * s
    trio = []
    for _ in range(3):
        trio.append(center + (m / 3 + x) * B)
        x = (m.cross(x) * SQRT3 - x) / 2
    return center, trio


def attach(ring, word, tangents):
    require(len(tangents) == len(SITES), "wrong methyl count")
    carbons = list(ring)
    hydrogens = []
    parents = []
    for i, p in enumerate(ring):
        u = (ring[i - 1] - p) / A
        v = (ring[(i + 1) % N] - p) / A
        sides = [(u.cross(v) * (sign * SQRT3) - u - v) / 2 for sign in (1, -1)]
        if i in SITES:
            k = SITES.index(i)
            m = sides.pop(int(word[k]))
            center, trio = methyl(p, m, sides[0], tangents[k])
            parents.extend([len(carbons)] * 3)
            carbons.append(center)
            hydrogens.extend(trio)
        for h in sides:
            hydrogens.append(p + h * B)
            parents.append(i)
    return carbons, hydrogens, parents


def distance2(p, q):
    """Lower endpoint for the squared distance, in units of SCALE^-2."""
    return sum(max(0, a.lo - b.hi, b.lo - a.hi) ** 2 for a, b in zip(p, q, strict=True))


def contacts(record, twice_limit):
    c, h, owners = record
    require(len(c) == 26 and len(h) == len(owners) == 52, "atom count")
    cc = min(
        distance2(c[i], c[j])
        for i, j in combinations(range(len(c)), 2)
        if (i, j) not in EDGES
    )
    ch = min(
        distance2(v, w)
        for i, v in enumerate(c)
        for j, w in enumerate(h)
        if owners[j] != i
    )
    hh = min(
        distance2(h[i], h[j])
        for i, j in combinations(range(len(h)), 2)
        if owners[i] != owners[j]
    )
    require(
        cc > (251 * SCALE) ** 2
        and ch > (216 * SCALE) ** 2
        and 4 * hh > (twice_limit * SCALE) ** 2,
        "short nonbonded contact",
    )
    return [isqrt(d) * 1000 // SCALE for d in (cc, ch, hh)]


def approximations(record):
    c, h, parents = record

    def paired(points):
        xyz = [p.xyz() for p in points]
        return xyz, [(-x, y, z) for x, y, z in xyz]

    a, b = paired(c)
    d, e = paired(h)
    return (a, d, parents), (b, e, parents)


def certificate(data, shared):
    words = ["0" + "".join(t) for t in product("01", repeat=7)]
    require(data["scale"] == SCALE, "wrong scale")
    if shared:
        # All except simultaneous zero at ring positions 0 and 16.
        words = ["".join(t) for t in product("01", repeat=8) if "1" in (t[0], t[-1])]
        common = data["shared"]
        ring = enclose(common["pm"])
        angles = common["tangents"]
        require(
            len(angles) == 8 and all(len(t) == 2 for t in angles),
            "expected phase pairs",
        )
    else:
        require(set(data["individual"]) == set(words), "missing or extra words")
    witnesses = {}
    mirrors = {}
    bounds = []
    for word in words:
        if shared:
            tangents = [pair[int(bit)] for pair, bit in zip(angles, word, strict=True)]
        else:
            trial = data["individual"][word]
            ring = enclose(trial["pm"])
            tangents = trial["tangents"]
        record = attach(ring, word, tangents)
        bounds.append(contacts(record, 401 if shared else 424))
        reflected = word.translate(str.maketrans("01", "10"))
        witnesses[word], mirrors[reflected] = approximations(record)
    for word, record in mirrors.items():
        witnesses.setdefault(word, record)
    require(len(witnesses) == 256, "incomplete reflected coverage")
    return {
        "words": len(witnesses),
        "before_reflection": len(words),
        "root_boxes": 1 if shared else len(words),
        "bounds_in_thousandths_pm": dict(
            zip(("CC", "CH", "HH"), map(min, zip(*bounds, strict=True)), strict=True)
        ),
    }, witnesses


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path)
    data = json.loads(parser.parse_args().points.read_text())
    print(
        json.dumps(
            {k: certificate(data, k == "shared")[0] for k in ("shared", "individual")},
            indent=2,
        )
    )
