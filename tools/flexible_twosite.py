"""Exact local witnesses for pairs of methylated ring sites at distance two.

Run without arguments for a deterministic JSON certificate. Coordinates and
unit rays are multiplied by sqrt(3). Only the two infinite trans tails beyond
the checked levels and the routing of whole rings need separate arguments.
"""

import json
from fractions import Fraction as F
from itertools import combinations, product

CC, CH = 154, 109
LEVELS = 10
RAYS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
AXIS = (0, 1, 1)
WORDS = ("00", "01", "10", "11")


def add(x, y, factor=1):
    return tuple(a + factor * b for a, b in zip(x, y, strict=True))


def scale(x, factor):
    return tuple(a * factor for a in x)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b * f - c * e, c * d - a * f, a * e - b * d


def turn(frame, axis, t):
    """Rotate by 2 arctan(sqrt(3) t) about the stored axis divided by sqrt(3)."""
    out = []
    for v in frame:
        w = add(scale(v, 1 - 3 * t * t), cross(axis, v), 2 * t)
        w = add(w, axis, 2 * t * t * dot(axis, v))
        out.append(scale(w, F(1, 1 + 3 * t * t)))
    return tuple(out)


def settings():
    """Each arm takes the first twist, second twist and methyl phase."""
    for bits in WORDS:
        arms = []
        for i, bit in enumerate(bits):
            s = (-1) ** (i + int(bit))
            arms.append((F(-s, 6), F(s, 10), F(s, 10)))
        yield "single", bits, arms

    # The next two families keep their ring positions fixed within each family.
    for bits in ("00", "01", "10"):
        arms = []
        for i, bit in enumerate(bits):
            s = (-1) ** i
            arms.append((F(-3 * s, 4), F(-2 * s, 11), F(s * int(bit), 8)))
        yield "omit_11", bits, arms
    for bits, phases in (
        ("00", (F(4, 17), F(-1, 20))),
        ("01", (F(1, 8), F(1, 8))),
        ("11", (F(-1, 20), F(4, 17))),
    ):
        yield "omit_10", bits, [(F(-3, 26), F(3, 5), p) for p in phases]


def check_star(rays):
    if len(rays) != 4 or any(dot(v, v) != 3 for v in rays):
        raise ArithmeticError("invalid number or length of rays")
    if any(dot(u, v) != -1 for u, v in combinations(rays, 2)):
        raise ArithmeticError("invalid tetrahedral angle")


def build(bits, arms):
    # Backbone parents are signed levels, methyl parents lie just beyond the keys.
    carbons = {0: (0, 0, 0)}
    hydrogens = {0: [scale(u, CH) for u in RAYS[2:]]}
    bonds = set()
    projections = []
    check_star(RAYS)
    for i, (bit, (x, y, w)) in enumerate(zip(bits, arms, strict=True)):
        j, k, h = 1 - i, 2 + int(bit), 3 - int(bit)
        side = (-1) ** i
        first = turn(RAYS, RAYS[i], x)
        tail = turn(first, scale(first[j], -1), y)
        methyl = turn(first, scale(first[k], -1), w)
        for frame in (first, tail, methyl):
            check_star(frame)
        if first[i] != RAYS[i] or first[j] != tail[j] or first[k] != methyl[k]:
            raise ArithmeticError("rotation moved its axis")

        # Ring traversal is from arm 0 through the center to arm 1.
        u, v, m, r = (scale(first[t], -1) for t in (1, 0, k, h))
        det = dot(cross(add(u, r, -1), add(v, r, -1)), add(m, r, -1))
        if det != 16 * (-1) ** int(bit):
            raise ArithmeticError("orientation mismatch")

        p = scale(RAYS[i], CC)
        leaf = side * (LEVELS + 1)
        carbons[leaf] = add(p, first[k], -CC)
        bonds.add(frozenset((side, leaf)))
        hydrogens[leaf] = [
            add(carbons[leaf], methyl[t], CH) for t in range(4) if t != k
        ]
        hydrogens[side] = [add(p, first[h], -CH)]
        for n in range(1, LEVELS + 1):
            parent = side * n
            carbons[parent] = p
            bonds.add(frozenset((parent - side, parent)))
            if n > 1:
                hydrogens[parent] = [add(p, ray, CH * (-1) ** n) for ray in tail[2:]]
            p = add(p, tail[j] if n % 2 else tail[i], CC * (-1) ** n)

        # Signed projections on (0,1,1)/sqrt(2), multiplied by sqrt(6).
        steps = (RAYS[i], scale(tail[j], -1), tail[i])
        a, b, c = (side * dot(v, AXIS) for v in steps)
        if min(a, b, c) <= 0 or min(a, b + c) ** 2 <= F(96, 25):
            raise ArithmeticError("insufficient outward projection")
        projections.append([str(a), str(b), str(c)])
    return carbons, hydrogens, bonds, projections


def square(p, q):
    v = add(p, q, -1)
    return F(dot(v, v), 3)


def certificate():
    fixed = {}
    rows = []
    for family, bits, arms in settings():
        carbons, hydrogens, bonds, projections = build(bits, arms)
        backbone = tuple(carbons[n] for n in range(-LEVELS, LEVELS + 1))
        if family != "single" and fixed.setdefault(family, backbone) != backbone:
            raise ArithmeticError("shared backbone changed")
        minima = {}
        counts = {}
        for i, j in combinations(carbons, 2):
            samples = {
                "HH": [square(p, q) for p, q in product(hydrogens[i], hydrogens[j])],
                "CH": [square(carbons[i], q) for q in hydrogens[j]]
                + [square(carbons[j], q) for q in hydrogens[i]],
            }
            if frozenset((i, j)) not in bonds:
                samples["CC"] = [square(carbons[i], carbons[j])]
            for kind, values in samples.items():
                counts[kind] = counts.get(kind, 0) + len(values)
                best = min(values)
                minima[kind] = min(minima.get(kind, best), best)
        for kind, bound in (
            ("CC", 251),
            ("CH", 216),
            ("HH", 205 if family == "single" else 198),
        ):
            if minima[kind] <= bound**2:
                raise ArithmeticError((family, bits, kind, minima[kind]))
        rows.append(
            {
                "family": family,
                "word": bits,
                "arm_parameters": [[str(t) for t in arm] for arm in arms],
                "scaled_projections": projections,
                "pairs": counts,
                "minimum_squared_pm2": {k: str(v) for k, v in minima.items()},
            }
        )
    expected = [
        (family, word)
        for family, omitted in (("single", None), ("omit_11", "11"), ("omit_10", "10"))
        for word in ("00", "01", "10", "11")
        if word != omitted
    ]
    if sorted((row["family"], row["word"]) for row in rows) != sorted(expected):
        raise ArithmeticError("missing or duplicate two-site witness")
    return {"levels_per_arm": LEVELS, "cases": rows}


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
