"""Replay a chair separation calculation for ideal six-membered rings.

Use --q 8/3 for the tetrahedral case. The optional --rdkit run relaxes
deterministic cyclohexane seeds in two force fields. That run is a model
sensitivity control. Its energies and geometries are numerical predictions,
and do not establish physical stability or experimental accuracy.

The geometric replay uses Decimal arithmetic and checks all fifteen pairs.
The JSON summary uses floats and rejects inputs too close to 1 or 3 to
preserve the strict bounds on the ratio and relative error.
The tolerance test safe_radius uses rational arithmetic including ties.
The scale-free ratio has geometric midpoint sqrt(R) under multiplicative
error in each squared distance. The arithmetic midpoint (1+R)/2 is also
reported to compare decision rules on relaxed numerical geometries.
This replay samples the continuous family. See UniversalNoiseHexCases.lean,
UniversalNoiseHexEnvelope.lean and UniversalNoiseHexRatio.lean for proofs.
"""

from __future__ import annotations

import argparse
import json
import math
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction
from importlib import import_module
from typing import Any

Point = tuple[D, D, D]
Triangle = tuple[D, D, D]
Report = dict[str, Any]
ZERO = D(0)
DEFAULTS = ("9/8", "3/2", "2", "16/7", "5/2", "8/3", "11/4", "299/100")


def safe_radius(q: Fraction, epsilon: Fraction) -> bool:
    """Exact strict inequality epsilon < k/2 after squaring positive sides."""
    if not 1 < q < 3 or epsilon < 0:
        raise ValueError("require 1 < q < 3 and nonnegative epsilon")
    return epsilon * (epsilon + q) < q * (3 - q)


def safe_relative_error(q: Fraction, epsilon: Fraction) -> bool:
    """Check ((1+epsilon)/(1-epsilon))² < R by reducing it to the gap test."""
    if not 0 <= epsilon < 1:
        raise ValueError("require 0 ≤ relative error < 1")
    v = ((1 + epsilon) / (1 - epsilon)) ** 2
    return safe_radius(q, (q + 1) * (v - 1) / (2 * v + 1))


def squared(p: Point, r: Point) -> D:
    return sum(((x - y) ** 2 for x, y in zip(p, r)), ZERO)


def frame(z: Triangle, u: tuple[Point, Point, Point]) -> list[Point]:
    # The doubled midpoints lie on the z axis. Alternate signs on walking
    # around the ring so opposite sites are indexed by i and i + 3.
    points = []
    for i in range(6):
        j = i % 3
        x, y, h = u[j]
        sign = (-1) ** i
        points.append((sign * x / 2, sign * y / 2, (z[j] + sign * h) / 2))
    return points


def gap(q: D) -> D:
    return (12 * q - 3 * q**2).sqrt() - q


def chair(q: D) -> list[Point]:
    a, b, s = (4 * q / 3).sqrt(), (1 - q / 3).sqrt(), q.sqrt()
    return frame((ZERO, ZERO, ZERO), ((a, ZERO, b), (-a / 2, s, b), (-a / 2, -s, b)))


def boat(q: D) -> list[Point]:
    z, s = (q * (3 - q)).sqrt(), q.sqrt()
    return frame(
        (ZERO, ZERO, z), ((D(-1), s, ZERO), (D(-1), -s, ZERO), (q - 1, ZERO, ZERO))
    )


def twist(q: D) -> list[Point]:
    t = gap(q) / 2
    a, b, d, h = (q + 1 + t).sqrt(), (q - t).sqrt(), (1 - t).sqrt(), t.sqrt()
    return frame((ZERO, h, -h), ((a, ZERO, ZERO), (-d, b, ZERO), (-d, -b, ZERO)))


def intermediate(q: D, r: D) -> tuple[list[Point], Triangle]:
    """Reconstruct the two triangles by factoring their planar Gram matrix."""
    if not 0 < r < gap(q) / 2:
        raise ValueError("require 0 < r < k/2")
    s = 4 * q * (q * (3 - q) + r) / (4 * q - r**2)
    c = (s + (s * (s - 4 * r)).sqrt()) / 2
    b = r * s / c
    diagonals = (q + 1 + r, q + 1 - b, q + 1 - c)
    x = diagonals[0].sqrt()
    y = (1 - q) / x
    v = (diagonals[1] - y**2).sqrt()
    w = (1 - q - y**2) / v
    z = (ZERO, (b - r).sqrt(), -(c - r).sqrt())
    return frame(z, ((x, ZERO, ZERO), (y, v, ZERO), (y, w, ZERO))), diagonals


def readings(p: list[Point]) -> list[D]:
    return [squared(p[i], p[i + 3]) for i in range(3)]


def audit(value: Fraction, steps: int = 32) -> Report:
    if not 1 < value < 3 or steps < 1:
        raise ValueError("require 1 < q < 3 and at least one subdivision")
    if not 1 < float(value) < 3:
        raise ValueError("q too close to a boundary for a float summary")
    with localcontext() as ctx:
        ctx.prec = 80 + 6 * len(str(value.denominator))
        q = D(value.numerator) / value.denominator
        k, w = gap(q), q * (3 - q)
        d = q + 1
        tol = D("1e-55") * min(q - 1, 3 - q) ** 2
        maximum = ZERO
        min_gap = min_spread = min_ratio = D("Infinity")
        examples = {}
        for j in range(-1, steps + 1):
            if j < 0:
                p, expected = chair(q), (d, d, d)
            elif j == 0:
                p, expected = boat(q), (d, d, (q - 1) ** 2)
            elif j == steps:
                p, expected = twist(q), (d + k / 2, d - k, d - k)
            else:
                p, expected = intermediate(q, k * j / (2 * steps))
            measured = readings(p)
            errors = [abs(x - y) for x, y in zip(measured, expected)]
            for i in range(6):
                errors.append(abs(squared(p[i], p[(i + 1) % 6]) - 1))
                errors.append(abs(squared(p[i], p[(i + 2) % 6]) - q))
            maximum = max(maximum, *errors)
            if maximum > tol or min(measured) <= 0:
                raise ArithmeticError(f"invalid frame for q={value}, step={j}")
            if j >= 0:
                min_gap = min(min_gap, max(abs(d - x) for x in measured))
                min_spread = min(min_spread, max(measured) - min(measured))
                min_ratio = min(min_ratio, max(measured) / min(measured))
            if j in (-1, 0, steps):
                label = {-1: "chair", 0: "boat", steps: "twist"}[j]
                examples[label] = [float(x) for x in measured]
        if abs(min_gap - k) > tol or abs(min_spread - w) > tol:
            raise ArithmeticError("failed sharp gap or spread check")
        if abs(min_ratio - (d + k / 2) / (d - k)) > tol:
            raise ArithmeticError("failed scale-free ratio check")
        # With a common offset, shift the boat by W/2 toward the chair.
        # Taking the midpoint of the aligned vectors gives errors W/4.
        offset = [x + w / 2 for x in readings(boat(q))]
        if any(abs(abs(x - d) - w / 2) > tol for x in offset):
            raise ArithmeticError("failed offset ambiguity check")
        if sum(abs(x - d) > tol for x in readings(boat(q))) != 1:
            raise ArithmeticError("failed outlier ambiguity check")
        # At relative error e the chair ratio is at most (1+e)/(1-e).
        # The nonchair ratio is at least R*(1-e)/(1+e). The intervals
        # first overlap at sqrt(R), with a common chair/twist reading.
        threshold = min_ratio.sqrt()
        relative = (threshold - 1) / (threshold + 1)
        if not (1 < float(threshold) and 0 < float(relative) < 1):
            raise ValueError("q too close to a boundary for a float summary")
        high, low = d + k / 2, d - k
        scaled_chair = (high * low).sqrt()
        if (
            abs(high * (1 - relative) - scaled_chair * (1 + relative)) > tol
            or abs(low * (1 + relative) - scaled_chair * (1 - relative)) > tol
        ):
            raise ArithmeticError("failed multiplicative ambiguity check")
        return {
            "q": str(value),
            "frames": steps + 2,
            "maximum_squared_distance_residual": float(maximum),
            "opposite_squares": examples,
            "minimum_nonchair_gap": float(min_gap),
            "minimum_nonchair_spread": float(min_spread),
            "minimum_nonchair_ratio": float(min_ratio),
            "geometric_midpoint_ratio": float(threshold),
            "arithmetic_midpoint_ratio": float((1 + min_ratio) / 2),
            "exclusive_relative_error_unknown_scale": float(relative),
            "exclusive_radius": float(k / 2),
            "exclusive_radius_unknown_common_offset": float(w / 4),
            "one_outlier_ambiguous_at_zero": True,
        }


def diagnostics(xyz: list[list[float]]) -> Report:
    """Normalize squared diagonals by the mean squared carbon bond length."""
    bonds, angles = [], []
    for i in range(6):
        x, y, z = xyz[i - 1], xyz[i], xyz[(i + 1) % 6]
        length = math.dist(y, z)
        bonds.append(length)
        cos = (math.dist(x, y) ** 2 + length**2 - math.dist(x, z) ** 2) / (
            2 * math.dist(x, y) * length
        )
        angles.append(math.degrees(math.acos(cos)))
    scale = sum(x**2 for x in bonds) / 6
    raw = [math.dist(xyz[i], xyz[i + 3]) ** 2 for i in range(3)]
    d = [x / scale for x in raw]
    score = max(abs(x - 11 / 3) for x in d)
    spread = max(d) - min(d)
    bound = (4 * math.sqrt(6) - 8) / 6
    ideal_ratio = (11 / 3 + bound) / (11 / 3 - 2 * bound)
    ratio = max(raw) / min(raw)
    gap_by_unit = [max(abs(x / bond**2 - 11 / 3) for x in raw) for bond in bonds]
    spread_by_unit = [(max(raw) - min(raw)) / bond**2 for bond in bonds]
    return {
        "bond_range_angstrom": [min(bonds), max(bonds)],
        "bond_lengths_angstrom": bonds,
        "rms_bond_angstrom": math.sqrt(scale),
        "angle_range_deg": [min(angles), max(angles)],
        "opposite_squares_normalized": d,
        "gap_score": score,
        "spread_score": spread,
        "gap_below_ideal_midpoint": score < bound,
        "spread_below_ideal_midpoint": spread < 4 / 9,
        "ratio": ratio,
        "ratio_below_geometric_midpoint": ratio < math.sqrt(ideal_ratio),
        "ratio_below_arithmetic_midpoint": ratio < (1 + ideal_ratio) / 2,
        "gap_by_bond_unit": gap_by_unit,
        "spread_by_bond_unit": spread_by_unit,
        "units_below_gap_midpoint": sum(x < bound for x in gap_by_unit),
        "units_below_spread_midpoint": sum(x < 4 / 9 for x in spread_by_unit),
    }


def relax(seed: list[Point], name: str) -> Report:
    chem = import_module("rdkit.Chem")
    ff = import_module("rdkit.Chem.AllChem")
    mol = chem.MolFromSmiles("C1CCCCC1")
    conf = chem.Conformer(6)
    for i, p in enumerate(seed):
        conf.SetAtomPosition(i, tuple(1.54 * float(v) for v in p))
    mol.AddConformer(conf)
    mol = chem.AddHs(mol, addCoords=True)
    if name == "UFF":
        field = ff.UFFGetMoleculeForceField(mol, vdwThresh=100.0)
    else:
        params = ff.MMFFGetMoleculeProperties(mol, mmffVariant=name)
        field = ff.MMFFGetMoleculeForceField(mol, params, nonBondedThresh=100.0)
    field.Initialize()
    initial = field.CalcEnergy()
    status = field.Minimize(maxIts=3000, forceTol=1e-8, energyTol=1e-12)
    final = field.CalcEnergy()
    norm = math.sqrt(sum(g * g for g in field.CalcGrad()))
    xyz = [list(mol.GetConformer().GetAtomPosition(i)) for i in range(6)]
    return {
        "initial_energy_kcal_mol": initial,
        "final_energy_kcal_mol": final,
        "status": status,
        "gradient_norm": norm,
        "carbon_xyz_angstrom": xyz,
        **diagnostics(xyz),
    }


def controls() -> Report:
    q = D(8) / 3
    return {
        "rdkit": import_module("rdkit.rdBase").rdkitVersion,
        "scope": "Unconstrained cyclohexane relaxations from ideal 1.54 angstrom seeds with explicit H. Seed names do not assign final conformer labels.",
        "fields": {
            name: {
                "chair_seed": relax(chair(q), name),
                "twist_seed": relax(twist(q), name),
            }
            for name in ("MMFF94", "UFF")
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--q", action="append", help="squared two-step distance")
    parser.add_argument("--steps", type=int, default=32)
    parser.add_argument("--rdkit", action="store_true", help="add cyclohexane controls")
    args = parser.parse_args()
    try:
        rows = [audit(Fraction(q), args.steps) for q in args.q or DEFAULTS]
        report: Report = {"ideal": rows}
        if args.rdkit:
            report["cyclohexane"] = controls()
    except (ValueError, ZeroDivisionError, ModuleNotFoundError) as e:
        parser.error(str(e))
    print(json.dumps(report, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()
