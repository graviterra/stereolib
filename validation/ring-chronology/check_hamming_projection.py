"""Certify registered projections of Hamming and Golay rings.

Run check_balanced_closure.py to exercise this verifier.
The arm and projection checks apply to every sign assignment. The supplied
witnesses select examples to export, not an enumeration of compatible lifts.
Bond directions, hydrogen positions and projection rounding are enclosed on
the outward 160-bit grid. Only the optional molecular replay uses floats.
"""

import gzip
import io
import json
import sys
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import combinations
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from check_independent_polyene_arms import (
    ONE,
    SCALE,
    ZERO,
    Interval,
    add,
    bracket,
    dot,
    extend,
    iv,
    left,
    lower,
    rotate,
    sector,
)
from check_metric_drawings import chemistry
from metric_arm_witness import UNIT, equations, invert, midpoint, particles
from polyene_projection import increments


@dataclass(frozen=True)
class Projection:
    order: int
    ticks: int
    grid: int
    box: F
    limit: int

    @property
    def tick(self):
        return self.grid // self.ticks

    def chebyshev_sign(self, x):
        """Sign of U_(n-1)(x/SCALE) with denominators cleared at every step."""
        prev, now = 0, 1
        for _ in range(self.order - 1):
            prev, now = now, 2 * x * now - SCALE**2 * prev
        return now

    def cosine(
        self,
    ):
        # The roots of U_(n-1) are cos(k*pi/n), k=1,...,n-1. Use 3 < pi < 22/7
        # and alternating cosine bounds to isolate the largest.
        lo, hi = (
            (F(994, 1000), F(9955, 10000))
            if self.order == 31
            else (F(987, 1000), F(993, 1000))
        )
        t = F(3, self.order)
        assert 1 - (2 * t) ** 2 / 2 + (2 * t) ** 4 / 24 < lo
        assert lo < 1 - F(22, 7 * self.order) ** 2 / 2
        assert 1 - t**2 / 2 + t**4 / 24 < hi
        a, b = iv(lo).lo, iv(hi).hi
        assert self.chebyshev_sign(a) < 0 < self.chebyshev_sign(b)
        while b - a > 1:
            mid = (a + b) // 2
            if self.chebyshev_sign(mid) < 0:
                a = mid
            else:
                b = mid
        return Interval(a, b)

    def reference(
        self,
    ):
        u = self.cosine()
        v = (ONE - u * u).sqrt()
        heading = (u, v, ZERO)
        steps = []
        for side in (0, 1):
            lo, hi = bracket(side, F(v.lo + v.hi, 2 * SCALE))
            a, b = iv(lo).lo, iv(hi).hi
            extend(side, heading, Interval(a, b))  # prove continuity on the bracket
            while b - a > 1:
                m = (a + b) // 2
                f = extend(side, heading, Interval(m, m))[0]
                if f.hi < 0:
                    a = m
                elif f.lo > 0:
                    b = m
                else:
                    break
            assert extend(side, heading, Interval(a, a))[0].hi < 0
            assert extend(side, heading, Interval(b, b))[0].lo > 0
            steps.append(extend(side, heading, Interval(a, b))[1])
        return heading, steps, sector(heading, steps)[2]

    def enclose(self, arm, heading, rise):
        """Fit one vertical displacement while preserving the planar endpoint."""
        # equations() measures its third argument in units of 1/UNIT angstrom.
        target = F(rise * UNIT, self.ticks)
        centre = [ZERO] * 4
        for _ in range(6):
            f, jac, _ = equations(arm, heading, target, centre)
            centre = [
                midpoint(x - dot(row, f))
                for x, row in zip(centre, invert(jac), strict=True)
            ]
        f, jac, _ = equations(arm, heading, target, centre)
        inverse = invert(jac)
        radius = iv(self.box).hi
        box = [Interval(x.lo - radius, x.hi + radius) for x in centre]
        _, matrix, directions = equations(arm, heading, target, box)
        correction = max(dot(row, f).magnitude() for row in inverse)
        bound = max(
            sum(
                ((ONE if i == j else ZERO) - dot(row, col)).magnitude()
                for j, col in enumerate(zip(*matrix, strict=True))
            )
            for i, row in enumerate(inverse)
        )
        ratio = correction / self.box + bound
        assert ratio < 1
        assert directions[0][2].lo > 0
        assert all(v[2].lo > 0 or v[2].hi < 0 for v in directions)
        return particles(directions, heading), ratio

    def geometry(self, coeffs):
        heading, steps, shift = self.reference()
        u, v, _ = heading
        c, s = u * u - v * v, (u + u) * v
        co, si = ONE, ZERO
        origin = (ZERO,) * 3
        rows = []
        atoms = []
        ratios = []
        for i, (a, b) in enumerate(coeffs):
            carbons = [None] * 12
            for side, rise in enumerate((a, -b)):
                pts, ratio = self.enclose(steps[side], heading, rise)
                ratios.append(ratio)
                for k, p in enumerate(pts):
                    # Six C atoms, one vinyl H, then five pairs of methylene H.
                    parent = k if k < 6 else (k - 5) // 2
                    index = 5 - parent if side else 6 + parent
                    q = add(origin, rotate(left(p) if side else p, co, si))
                    atoms.append((12 * i + index, int(k >= 6), q))
                    if k < 6:
                        carbons[index] = q
            rows.append(carbons)
            origin = add(origin, rotate(shift, co, si))
            co, si = co * c - si * s, si * c + co * s
        assert all(v.lo <= 0 <= v.hi for v in origin)
        assert len(atoms) == 34 * self.order
        return rows, atoms, max(ratios)

    def rounded(self, interval, grid):
        z = (grid * (interval.lo + interval.hi) + SCALE) // (2 * SCALE)
        assert (z - 1) * SCALE <= grid * interval.lo and grid * interval.hi <= (
            z + 1
        ) * SCALE
        return z

    def projection(self, rows):
        points = [
            [self.rounded(x, self.grid), self.rounded(y, self.grid)]
            for row in rows
            for x, y, _ in row
        ]
        assert len(set(map(tuple, points))) == len(points) == 12 * self.order
        return {"xy": points, "error": 1, "units_per_angstrom": self.grid}

    def recover(self, view):
        """Read all integer coefficients without knowing the signs or enumerating lifts."""
        if (
            view.get("units_per_angstrom") != self.grid
            or len(view["xy"]) != 12 * self.order
        ):
            raise ValueError("unexpected block count or projection grid")
        arms, drift = increments(view)
        recovered = []
        uncertainty = 0
        for pair in arms:
            row = []
            for lo, hi in pair:
                # Every point of this interval must round to the same tick.
                z = (lo + hi + self.tick) // (2 * self.tick)
                centre = z * self.tick
                assert lo <= centre <= hi
                error = max(centre - lo, hi - centre)
                assert 2 * error < self.tick
                uncertainty += error
                row.append(z)
            recovered.append(tuple(row))
        # A nonzero integer closure residual cannot be cancelled by these errors.
        assert uncertainty + drift < self.tick
        return recovered, uncertainty, drift

    def clearance(self, atoms, coeffs):
        """Independent signs give a lower bound even before imposing closure."""
        minima = [(1000 * SCALE) ** 2] * 3
        for (i, h, p), (j, g, q) in combinations(atoms, 2):
            gap = abs(i - j)
            if min(gap, 12 * self.order - gap) + h + g < 4:
                continue
            d2 = lower(p, q, i // 6 != j // 6)
            minima[h + g] = min(minima[h + g], d2)
        # The relative translation between any two block centres uses a
        # sub-sum of signed rises. Bound its norm by the full absolute sum.
        travel = sum(abs(z) for pair in coeffs for z in pair)
        assert travel * 1000 < 3 * self.ticks
        floors = [
            (isqrt(v * 10**8) * self.ticks - travel * SCALE * 10**4)
            // (SCALE * self.ticks)
            for v in minima
        ]
        assert all(
            a >= b for a, b in zip(floors, (34000, 24000, 20000), strict=True)
        ), floors
        return floors, travel

    def spatial(self, rows, coeffs, signs):
        """Give RDKit decimal coordinates on its own twelve-place export grid."""
        coords = []
        z = 0
        grid = 10**12
        for row, (a, b), (s, t) in zip(rows, coeffs, signs, strict=True):
            z += b * t
            for i, (x, y, h) in enumerate(row):
                depth = iv(F(z, self.ticks)) + iv(t if i < 6 else s) * h
                coords.append([self.rounded(q, grid) / grid for q in (x, y, depth)])
            z += a * s
        assert z == 0
        return coords

    def writer(self, out):
        name = out / f"{self.order}-models.sdf"
        if self.order == 31:
            return name.open("w", encoding="ascii")
        return io.TextIOWrapper(
            gzip.GzipFile(str(name) + ".gz", mode="wb", compresslevel=3, mtime=0),
            encoding="ascii",
        )

    def verify(self, coeffs, witnesses, out=None):
        """Verify the metric reduction and optional examples, without counting lifts."""
        if not __debug__:
            raise RuntimeError("run with assertions enabled")
        coeffs = [tuple(row) for row in coeffs]
        assert len(coeffs) == self.order and all(len(row) == 2 for row in coeffs)
        assert all(
            type(z) is int and abs(z) <= self.limit for row in coeffs for z in row
        )
        rows, atoms, ratio = self.geometry(coeffs)
        view = self.projection(rows)
        found, error, drift = self.recover(view)
        assert found == coeffs
        floors, travel = self.clearance(atoms, coeffs)
        for word, signs in witnesses.items():
            assert len(signs) == self.order and all(
                s in (-1, 1) and t in (-1, 1) for s, t in signs
            )
            assert word == "".join("Z" if s == t else "E" for s, t in signs)
            assert (
                sum(a * s + b * t for (a, b), (s, t) in zip(found, signs, strict=True))
                == 0
            )
        if out is not None:
            out.mkdir(parents=True, exist_ok=True)
            (out / f"{self.order}-projection.json").write_text(
                json.dumps(view, indent=2) + "\n", encoding="ascii"
            )
            with self.writer(out) as stream:
                for index, (word, signs) in enumerate(sorted(witnesses.items())):
                    chemistry(
                        stream,
                        f"{self.order}-{index}",
                        self.spatial(rows, coeffs, signs),
                        word,
                    )
        return {
            "sites": self.order,
            "carbons": 12 * self.order,
            "hydrogens": 22 * self.order,
            "interval_scale": SCALE,
            "rise_ticks_per_angstrom": self.ticks,
            "xy_units_per_angstrom": self.grid,
            "xy_error_units": view["error"],
            "box_radius_denominator": self.box.denominator,
            "max_contraction_ratio_below_trillionths": int(ratio * 10**12) + 1,
            "first_xy": view["xy"][0],
            "first_recovered_coefficients": found[0],
            "recovered_pairs": len(found),
            "axis_and_join_drift_units": drift,
            "arm_error_units": error,
            "total_error_units": error + drift,
            "units_per_tick": self.tick,
            "centre_translation_bound_ticks": travel,
            "clearance_lower_1e-4_A_CC_CH_HH": floors,
            "witnesses": len(witnesses),
            "first_word": min(witnesses, default=None),
            "coordinate_readbacks": 0 if out is None else len(witnesses),
        }


def verify(coeffs, witnesses, out=None):
    n = len(coeffs)
    if n == 31:
        model = Projection(n, 10**11, 10**30, F(1, 10**35), 4_000_000)
    elif n in (23, 24):
        model = Projection(n, 10**15, 10**35, F(1, 10**40), 40_000_000_000)
    else:
        raise ValueError("expected 23, 24 or 31 sites")
    return model.verify(coeffs, witnesses, out)
