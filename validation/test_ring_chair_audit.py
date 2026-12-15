"""Exact boundary checks and independent coordinate tests for six-ring detection."""

import json
import math
import subprocess
import sys
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import pairwise
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_chair_audit as audit


class ChairAudit(unittest.TestCase):
    def test_closed_error_balls_touch_exactly(self):
        # Here q, k, all three diagonals and their midpoints are rational.
        q, k = F(16, 7), F(8, 7)
        d = q + 1
        twist = (d + k / 2, d - k, d - k)
        z = [(x + d) / 2 for x in twist]
        self.assertEqual(max(abs(x - d) for x in z), k / 2)
        self.assertEqual(max(abs(x - y) for x, y in zip(z, twist)), k / 2)
        self.assertTrue(audit.safe_radius(q, k / 2 - F(1, 10**100)))
        self.assertFalse(audit.safe_radius(q, k / 2))
        self.assertFalse(audit.safe_radius(q, k / 2 + F(1, 10**100)))
        with self.assertRaises(ValueError):
            audit.safe_radius(q, F(-1))

    def test_tetrahedral_extrema(self):
        row = audit.audit(F(8, 3))
        k = (4 * math.sqrt(6) - 8) / 3
        self.assertAlmostEqual(row["exclusive_radius"], k / 2)
        self.assertAlmostEqual(row["minimum_nonchair_spread"], 8 / 9)
        self.assertAlmostEqual(row["exclusive_radius_unknown_common_offset"], 2 / 9)
        self.assertTrue(row["one_outlier_ambiguous_at_zero"])
        examples = row["opposite_squares"]
        self.assertEqual(examples["chair"], [11 / 3] * 3)
        self.assertEqual(examples["boat"], [11 / 3, 11 / 3, 25 / 9])
        t = examples["twist"]
        self.assertAlmostEqual(max(t) / min(t), row["minimum_nonchair_ratio"])
        e = row["exclusive_relative_error_unknown_scale"]
        self.assertAlmostEqual((1 + e) / (1 - e), row["geometric_midpoint_ratio"])
        self.assertAlmostEqual(max(t) * (1 - e) ** 2, min(t) * (1 + e) ** 2)
        self.assertLess(
            row["geometric_midpoint_ratio"], row["arithmetic_midpoint_ratio"]
        )

    def test_multiplicative_tie_exactly(self):
        # k = 120/61 and R = 196/16 give rational sqrt(R) = 7/2.
        q, e = F(75, 61), F(5, 9)
        high, low, scaled = F(196, 61), F(16, 61), F(56, 61)
        self.assertEqual(high * (1 - e), scaled * (1 + e))
        self.assertEqual(low * (1 + e), scaled * (1 - e))
        self.assertTrue(audit.safe_relative_error(q, e - F(1, 10**100)))
        self.assertFalse(audit.safe_relative_error(q, e))
        self.assertFalse(audit.safe_relative_error(q, e + F(1, 10**100)))
        with self.assertRaises(ValueError):
            audit.safe_relative_error(q, F(1))

    def test_intermediate_frames(self):
        with localcontext() as ctx:
            ctx.prec = 70
            tol = D("1e-55")
            for q in (D("1.1"), D(2), D(8) / 3, D("2.99")):
                k = audit.gap(q)
                for j in range(1, 17):
                    p, _ = audit.intermediate(q, k * j / 34)
                    for i, site in enumerate(p):
                        dot = sum(
                            (x - y) * (z - y)
                            for x, y, z in zip(p[i - 1], site, p[(i + 1) % 6])
                        )
                        self.assertLess(abs(dot - (1 - q / 2)), tol)
                    a, b, c = [q + 1 - d for d in audit.readings(p)]
                    self.assertLess(abs(a * b + b * c + c * a), tol)
                    w = q * (3 - q)
                    self.assertLess(abs(4 * q * (w - a - b - c) - a * b * c), tol)
                    self.assertTrue(-k / 2 < a < 0 < b < k < c < w)
                    self.assertGreater(c - a, w)
                    self.assertGreater(
                        (q + 1 - a) * (q + 1 - k), (q + 1 - c) * (q + 1 + k / 2)
                    )

    def test_diagnostics_under_similarity(self):
        for seed, is_chair in ((audit.chair, True), (audit.twist, False)):
            p = seed(D(8) / 3)
            x = [[2.15 * float(t) - 31.1 for t in v] for v in reversed(p)]
            result = audit.diagnostics(x[1:] + x[:1])
            self.assertAlmostEqual(result["rms_bond_angstrom"], 2.15)
            for angle in result["angle_range_deg"]:
                self.assertAlmostEqual(angle, math.degrees(math.acos(-1 / 3)))
            self.assertEqual(result["gap_below_ideal_midpoint"], is_chair)
            self.assertEqual(result["spread_below_ideal_midpoint"], is_chair)
            self.assertEqual(result["ratio_below_geometric_midpoint"], is_chair)
            self.assertEqual(result["units_below_gap_midpoint"], 6 * int(is_chair))

    def test_cli_and_bounds(self):
        cmd = [sys.executable, "-B", str(ROOT / "tools" / "ring_chair_audit.py")]
        rows = json.loads(subprocess.check_output(cmd))["ideal"]
        self.assertEqual(sum(row["frames"] for row in rows), 272)
        for row in rows:
            self.assertLess(row["maximum_squared_distance_residual"], 1e-55)
        ratios = [row["minimum_nonchair_ratio"] for row in rows]
        self.assertTrue(all(a > b for a, b in pairwise(ratios)))
        for arg in (
            "--q=1",
            "--q=3",
            "--q=1/0",
            "--steps=0",
            f"--q={1 + F(1, 10**309)}",
            f"--q={3 - F(1, 10**20)}",
        ):
            run = subprocess.run(
                [*cmd, arg], check=False, capture_output=True, text=True
            )
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
