"""Focused exact tests for the all-angle local packing certificate."""

import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_packing_local as local


class LocalPackingTests(unittest.TestCase):
    def test_replay(self):
        report = local.certify(local.seed())
        self.assertEqual((report["full_dimension"], report["core_dimension"]), (39, 37))
        self.assertEqual(report["active_inequalities"], 21)
        self.assertEqual(report["inactive_inequalities"], 120)
        self.assertGreater(F(report["inactive_slack_lower"]), F("0.16112"))
        self.assertGreater(F(report["multiplier_lower"]), F("0.003966"))
        self.assertGreater(F(report["growth_lower"]), F("0.000028"))
        self.assertLess(F(report["full_q_upper"]), F("0.0000017"))
        self.assertLess(F(report["core_q_upper"]), F("0.0000017"))
        lo, hi = F(report["delta_lower"]), F(report["delta_upper"])
        self.assertLess(F("0.29826385221713791754"), lo)
        self.assertLess(lo, hi)
        self.assertLess(hi, F("0.29826385221713791759"))

    def test_two_sided_inverse_on_actual_systems(self):
        x = local.seed()
        rows, _ = local.constraints()
        for core in (False, True):
            selected = [r for r in rows if not core or 10 not in (r.i, r.j)]
            inv, _, _, _ = local.solve_box(x, selected, core=core)
            pins = {0, 1, 2, 4, 5, 8, 30}
            if core:
                pins.update({31, 32})
            jac = [
                [v for i, v in enumerate(local.evaluate(r, x)[1]) if i not in pins]
                for r in selected
            ]
            for left, right in ((inv, jac), (jac, inv)):
                for i, row in enumerate(left):
                    for j, col in enumerate(zip(*right, strict=True)):
                        dot = sum(
                            a * b for a, b in zip(row, col, strict=True) if a and b
                        )
                        self.assertEqual(dot, int(i == j))

    def test_secant_and_constraint_signs(self):
        x = local.seed()
        y = [val + F((k % 11) ** 2 - 20, 10**5) for k, val in enumerate(x)]
        mid = [(a + b) / 2 for a, b in zip(x, y, strict=True)]
        active, inactive = local.constraints()
        for r in active + inactive:

            def slack(vec, r=r):
                z = sum((vec[3 * r.i + k] - vec[3 * r.j + k]) ** 2 for k in range(3))
                if r.kind == "lower":
                    return z - (F(8, 3) - vec[-1])
                if r.kind == "upper":
                    return F(8, 3) + vec[-1] - z
                return z - 1

            value, gradient = local.evaluate(r, mid)
            self.assertEqual(slack(mid), value)
            diff = sum(g * (b - a) for g, a, b in zip(gradient, x, y, strict=True))
            self.assertEqual(slack(y) - slack(x), diff)

    def test_reject_degenerate_or_inexact_inputs(self):
        with self.assertRaisesRegex(ValueError, "singular"):
            local.inverse([[F(1), F(2)], [F(2), F(4)]])
        x = local.seed()
        with self.assertRaisesRegex(ValueError, "fractions"):
            local.certify(list(map(float, x)))
        x[6:9] = x[3:6]
        with self.assertRaisesRegex(ValueError, "area pin"):
            local.certify(x)

    def test_reject_bad_active_and_inactive_trials(self):
        x = local.seed()
        x[-1] += F(1, 10000)
        with self.assertRaisesRegex(ValueError, "active box"):
            local.certify(x)
        x = local.seed()
        x[30:33] = x[18:21]
        with self.assertRaisesRegex(ValueError, "inactive inequality"):
            local.certify(x)


if __name__ == "__main__":
    unittest.main()
