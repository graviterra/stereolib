"""Uniform certificates for the seven local arm shapes and every allowed join.

One interval Newton test per template encloses every rise in [-1e-12,1e-12]
angstroms. The contact bounds range over all relative depth signs, with an
extra allowance for the change in origins between neighbouring parts.
Run with python-flint and assertions on.
"""

import json
import sys
from itertools import combinations, product
from pathlib import Path

from flint import arb, arb_mat, ctx

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from mixed_ring_geometry import (
    RANGE,
    SEEDS,
    add,
    advance,
    arm_atoms,
    atoms,
    cross,
    equations,
    rot,
    scale,
    seed,
    uniform,
)
from mixed_ring_layout import Part


def down(x, factor=10000):
    return int((x * factor).lower().floor().unique_fmpz())


def screen(margins, a, b, q, dist, independent):
    x, y, z = a.point
    u, v, w = q
    count = int(a.hydrogen) + int(b.hydrogen)
    if (count or dist < 2) and dist < 4:
        return
    planar = (x - u) * (x - u) + (y - v) * (y - v)
    if count == 0 and dist >= 2:
        margins[3] = min(margins[3], down(planar.sqrt()))
    if dist >= 4:
        for depth in (z - w, z + w) if independent else (z - w,):
            # Origins are separated by at most two prescribed rises.
            value = (planar + depth * depth).sqrt() - arb(2) / RANGE
            margins[count] = min(margins[count], down(value))


def block(part, templates, margins):
    parts = list(atoms(part, [templates[j][0] for j in part.arms]))
    for atom in parts:
        x, y, _ = atom.point
        if part.name == "C":
            assert arb("-0.2") < x < arb("6.1") and arb("-1.4") < y < arb("5.4")
        else:
            assert arb("-0.3") < x < arb(134 * part.pitch - 120) / 100
            assert abs(y) < arb("2.6")
    for a, b in combinations(parts, 2):
        if a.parent == b.parent and a.distance == b.distance == 2:
            # Two hydrogens on the same pendant methyl are two bonds apart.
            continue
        dist = abs(a.parent - b.parent) + a.distance + b.distance
        screen(margins, a, b, b.point, dist, a.arm != b.arm)
    return parts


def join(margins, part, first, second):
    length = max(a.parent for a in first) + 1
    delta = scale(arb(1) / 100, advance(part))
    moved = [add(delta, rot(b.point, int(part.name == "C"))) for b in second]
    for a, (b, q) in product(first, zip(second, moved, strict=True)):
        dist = length + b.parent - a.parent + a.distance + b.distance
        screen(margins, a, b, q, dist, True)


def sensitivity():
    """Enclose the derivative in angstroms per angstrom of rise."""
    t = seed("S")
    active = SEEDS["S"][2]
    assert active == (2, 3, 4, 5)
    for i in active:
        t[i] += arb(0, arb(1) / 10**8)
    _, jac, steps = equations("S", t, arb(0))
    speed = jac.inv() * arb_mat([[0], [0], [arb(2) / 3], [0]])
    bounds = []
    for j in (4, 5, 6):
        change = (0, 0, 0)
        for k, i in enumerate(active):
            if i + 1 >= j:
                continue
            tail = tuple(map(sum, zip(*steps[i + 1 : j], strict=True)))
            change = add(
                change, scale(3 * speed[k, 0] / (1 + t[i] ** 2), cross(steps[i], tail))
            )
        for axis in [0, 1] if j != 6 else [1]:
            assert arb("0.0019") < abs(change[axis]) < arb("0.53")
            bounds.append(down(abs(change[axis]), 10**5))
    return bounds


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    with ctx.workprec(256):
        templates = uniform()
        # At least four steps of core already exceed every local threshold.
        # A longer core only increases the separation across it. This
        # additional bound covers all internal sp atoms from step four on.
        for k in "LRAB":
            assert all(a.point[0] > arb("-0.2") for a in arm_atoms(k, templates[k][0]))
        margins = [1000000] * 4
        types = {name: Part(name) for name in "STCHQ"}
        types.update({k: Part("D", k) for k in range(1, 6)})
        cells = {k: block(part, templates, margins) for k, part in types.items()}
        pairs = [
            ("S", "S"),
            ("S", "T"),
            ("T", "S"),
            ("T", "T"),
            ("C", "Q"),
            ("Q", "S"),
            ("S", "H"),
            ("H", "S"),
            ("S", "C"),
            ("C", "S"),
        ]
        for i in range(1, 6):
            pairs.extend([("S", i), (i, "S")])
        for a, b in pairs:
            join(margins, types[a], cells[a], cells[b])
        assert all(
            x > y for x, y in zip(margins, [34000, 24000, 20000, 15000], strict=True)
        )
        min_slope = min(
            down(abs(v[2]), 10**6)
            for k in SEEDS
            for v in templates[k][0][int(k == "A") :]
        )
        assert min_slope > 10000
        print(
            json.dumps(
                {
                    "templates": len(templates),
                    "blocks": len(cells),
                    "joins": len(pairs),
                    "lower_1e4_angstrom_CC_CH_HH_projectedCC": margins,
                    "min_abs_nonflat_unit_slope_1e6": min_slope,
                    "max_rise_denominator": RANGE,
                    "lower_abs_derivatives_x4_y4_x5_y5_y6_1e5": sensitivity(),
                },
                indent=2,
            )
        )


if __name__ == "__main__":
    main()
