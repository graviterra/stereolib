"""Validate exact root signs, all fifteen distances and unseen controls."""

import json
import math
import subprocess
import sys
import unittest
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations_with_replacement
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_chord_inverse as inv

CMD = [sys.executable, "-B", str(ROOT / "tools" / "ring_chord_inverse.py")]


class RingChordInverse(unittest.TestCase):
    def check_brackets(self, abc: inv.Triple):
        a, b, c = abc
        total = a + b + c
        pair = a * b + b * c + c * a
        fit = inv.enclose(abc)
        dl, du = fit.d
        tl, tu = fit.t
        # D belongs to the *upper* branch of the quadratic.
        self.assertGreaterEqual(dl, total / 3)
        self.assertLessEqual(3 * dl**2 - 2 * total * dl + pair, 0)
        self.assertGreaterEqual(3 * du**2 - 2 * total * du + pair, 0)
        self.assertGreater(tl, 0)
        self.assertLessEqual(tu, total / 6)
        self.assertLessEqual(tl**2 * (total + 2 * tl), a * b * c)
        self.assertGreaterEqual(tu**2 * (total + 2 * tu), a * b * c)
        for lower, upper in (fit.d, fit.t, fit.s, fit.q):
            self.assertLessEqual(lower, upper)
            self.assertLess(upper - lower, lower * F(1, 10**70))
        self.assertEqual(fit.s, ((dl - tu) / 2, (du - tl) / 2))
        self.assertEqual(fit.q, ((du + tl) / (du - tl), (dl + tu) / (dl - tu)))
        self.assertGreater(fit.q[0], 1)
        self.assertEqual(fit.q[1] == 3, a == b == c)

    def test_grid_and_extremes(self):
        for a, b, c in combinations_with_replacement(range(1, 11), 3):
            abc = F(a), F(b), F(c)
            self.check_brackets(abc)
            self.assertLess(inv.residual(abc, inv.enclose(abc)), D("1e-60"))
        count = 0
        for case in inv.examples():
            self.check_brackets(case)
            item = inv.audit(case)
            count += item["permutations"]
            self.assertGreater(D(item["q_decimal"]), 1)
            if item["q_unique"]:
                self.assertLess(D(item["q_decimal"]), 3)
        self.assertEqual(count, 37)

    def test_known_exact_endpoints(self):
        for abc, q, bond in [
            ((F(11, 3), F(11, 3), F(25, 9)), F(8, 3), F(1)),
            ((F(27, 7), F(15, 7), F(15, 7)), F(16, 7), F(1)),
            ((F(44), F(44), F(44)), F(3), F(11)),
        ]:
            fit = inv.enclose(abc)
            self.assertEqual(fit.q, (q, q))
            self.assertEqual(fit.s, (bond, bond))
            self.assertEqual(fit.d, ((q + 1) * bond,) * 2)
            self.assertEqual(fit.t, ((q - 1) * bond,) * 2)

    def test_scale_equivariance(self):
        a, b, c = inv.examples()[3]
        ref = inv.enclose((a, b, c))
        for k in [F(1, 10**66), F(7, 3), F(10**83)]:
            fit = inv.enclose((a * k, b * k, c * k))
            self.assertLessEqual(fit.q[0], ref.q[1])
            self.assertLessEqual(ref.q[0], fit.q[1])
            self.assertLessEqual(fit.s[0], k * ref.s[1])
            self.assertLessEqual(k * ref.s[0], fit.s[1])

    def test_cli_coordinates(self):
        run = subprocess.check_output([*CMD, "--abc", "3", "1", "2", "--points"])
        result = json.loads(run)["inverse"][0]
        xyz = [list(map(D, point)) for point in result["xyz"]]
        self.assertEqual(len(xyz), 6)
        with localcontext() as ctx:
            ctx.prec = 70
            target = [3, 1, 2]
            for i in range(3):
                chord = sum((x - y) ** 2 for x, y in zip(xyz[i], xyz[i + 3]))
                self.assertLess(abs(chord - target[i]), D("1e-60"))
            s, q = D(result["bond_square_decimal"]), D(result["q_decimal"])
            for i, center in enumerate(xyz):
                dot = sum(
                    (a - b) * (c - b)
                    for a, b, c in zip(xyz[i - 1], center, xyz[(i + 1) % 6])
                )
                self.assertLess(abs(dot - s * (1 - q / 2)), D("1e-60"))

    def test_held_out_chair(self):
        # An exact tetrahedral chair with all three raw chords equal.
        # The selected inverse is a different, planar exact chord fit.
        p = [[3, 1, 1], [1, 3, -1], [-1, 1, -3], [-3, -1, -1], [-1, -3, 1], [1, -1, 3]]
        seed = {"carbon_xyz_angstrom": p, "status": 0}
        panel = {"rdkit": "synthetic", "fields": {"test": {"chair": seed}}}
        out = subprocess.check_output(
            [*CMD, "--chair-report", "-"],
            input=json.dumps({"cyclohexane": panel}),
            text=True,
        )
        row = json.loads(out)["held_out"]["fields"]["test"]["chair"]
        self.assertEqual(row["raw_chord_squares"], [44.0] * 3)
        self.assertAlmostEqual(row["fit_angle_deg"], 120.0)
        self.assertAlmostEqual(
            row["observed_angle_range_deg"][0], math.degrees(math.acos(-1 / 3))
        )
        self.assertAlmostEqual(row["using_rms_bond"]["q"], 8 / 3)
        self.assertAlmostEqual(row["using_rms_bond"]["max_angle_error_deg"], 0)
        self.assertAlmostEqual(
            row["max_bond_error_angstrom"], math.sqrt(12) - math.sqrt(11)
        )
        self.assertAlmostEqual(
            row["max_span_error_angstrom"], math.sqrt(33) - math.sqrt(32)
        )

    def test_rejects_nonpositive(self):
        for value in ("0", "-1", "1/0", "nan"):
            run = subprocess.run(
                [*CMD, "--abc", "1", value, "3"],
                check=False,
                capture_output=True,
                text=True,
            )
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)

    def test_malformed_controls(self):
        for fields in ([], {"MMFF94": []}):
            run = subprocess.run(
                [*CMD, "--chair-report", "-"],
                input=json.dumps({"cyclohexane": {"rdkit": "test", "fields": fields}}),
                check=False,
                capture_output=True,
                text=True,
            )
            self.assertEqual(run.returncode, 2)
            self.assertNotIn("Traceback", run.stderr)


if __name__ == "__main__":
    unittest.main()
