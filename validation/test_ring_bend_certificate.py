"""Replay each rational certificate and independently solve its quadratic problem."""

import json
import sys
import unittest
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_bend_certificate as cert
from tools import ring_cell_audit as cell

LOW = F("0.1127091112")
HIGH = F("0.1127091113")


def optimum(u, v, r, factors):
    """Eliminate center and both endpoint shifts in the penalized objective.

    Per axis the quadratic part is -zᵀHz/2 and the linear term is gᵀz.
    A positive pivot replaces the constant by constant + g₀²/(2H₀₀).
    Return determinant and full maximum, without the score formula.
    """
    a, b, c = factors
    matrix = [[2 * (a - 1), F(1), F(1)], [F(1), 2 * b, F(-1)], [F(1), F(-1), 2 * c]]
    linear = [[-x - y, y, x] for x, y in zip(u, v, strict=True)]
    value = sum(x * y for x, y in zip(u, v, strict=True)) + (a + b + c) * r * r
    determinant = F(1)
    for k in range(3):
        pivot = matrix[k][k]
        if pivot <= 0:
            raise ArithmeticError("quadratic is not strictly concave")
        determinant *= pivot
        value += sum(row[k] ** 2 for row in linear) / (2 * pivot)
        for i in range(k + 1, 3):
            scale = matrix[i][k] / pivot
            for j in range(k + 1, 3):
                matrix[i][j] -= scale * matrix[k][j]
            for coord in linear:
                coord[i] -= scale * coord[k]
    return determinant, value


class BendTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = json.loads(json.dumps(cert.generate()))
        cls.host = cell.witness()

    def test_every_dual_optimum(self):
        sites = [list(map(F, p)) for p in self.host["sites"]]
        edges = self.host["edges"]
        expected = []
        for i in range(len(sites)):
            neighbors = sorted(j if k == i else k for j, k in edges if i in (j, k))
            expected.extend([i, j, k] for j, k in combinations(neighbors, 2))
        self.assertEqual(len(expected), 126)
        self.assertEqual([r[:3] for r in self.rows], expected)
        for i, j, k, a, b, c in self.rows:
            u, v = (
                [y - x for x, y in zip(sites[i], sites[endpoint], strict=True)]
                for endpoint in (j, k)
            )
            factors = F(a), F(b), F(c)
            det, value = optimum(u, v, LOW, factors)
            self.assertLess(value, 0)
            delta, score = cert.evaluate(cert.gram(u, v), LOW**2, factors)
            self.assertEqual(det, 2 * delta)
            self.assertEqual(value * delta, score)

    def test_pure_replay_and_neighboring_radii(self):
        with (
            patch.object(
                cert, "propose", side_effect=AssertionError("proposal reused")
            ),
            patch.object(
                cert, "sqrt", side_effect=AssertionError("floating verification")
            ),
        ):
            for radius in (0, LOW):
                result = cert.replay(self.rows, radius)
                self.assertEqual(result["status"], "verified")
                self.assertEqual(result["verified"], 126)
                self.assertGreater(F(result["minimum_delta"]), 0)
                self.assertLess(F(result["largest_score"]), 0)
            above = cert.replay(self.rows, HIGH)
            self.assertEqual(above["status"], "unresolved")
            self.assertEqual(above["verified"], 125)
            self.assertEqual(above["unresolved"], [[26, 23, 31]])
            self.assertGreater(F(above["largest_score"]), 0)

    def test_strict_bounds_and_singular_proposal(self):
        u, v = (1, 0, 0), ("-1/2", 0, 0)
        # Zero score at positive determinant is inconclusive.
        self.assertEqual(
            cert.evaluate(cert.gram(u, v), F(0), (F(3), F(1), F(1))), (3, 0)
        )
        self.assertFalse(cert.passes(u, v, 0, (3, 1, 1)))
        w = (-1, 0, 0)
        self.assertFalse(cert.passes(u, w, 0, (2, 1, 1)))  # zero determinant
        self.assertIsNotNone(cert.certify(u, w, "0.4142"))
        self.assertIsNone(cert.certify(u, w, "0.4143"))
        self.assertIsNone(cert.certify(u, (0, 1, 0), 0))
        self.assertIsNone(cert.certify(u, u, 0))
        # For this mixed-length input swapping arms swaps the outer roles.
        p, q = [3, 0, 0], [-1, 1, 0]
        factors = cert.certify(p, q, "3/10")
        self.assertIsNotNone(factors)
        a, b, c = factors
        self.assertTrue(cert.passes(q, p, "3/10", (a, c, b)))
        self.assertFalse(cert.passes(q, p, "3/10", (a, b, c)))

    def test_invalid_rows(self):
        for bad in (
            self.rows[:-1],
            [self.rows[1], *self.rows[1:]],
            self.rows[::-1],
            None,
        ):
            with self.assertRaises(ValueError):
                cert.replay(bad)
        for index, x in ((0, False), (3, 1.5), (4, "1/0"), (5, "nan")):
            rows = deepcopy(self.rows)
            rows[0][index] = x
            with self.assertRaises(ValueError):
                cert.replay(rows)
        for r in ("-1/10", 0.1, False):
            with self.assertRaises(ValueError):
                cert.replay(self.rows, r)
        with self.assertRaises(ValueError):
            cert.passes((0, 1), (1, 0, 0), LOW, (3, 1, 1))

    def test_large_diagnostic_preserves_verdict(self):
        rows = deepcopy(self.rows)
        rows[0][3] = "-1e-4400"
        result = cert.replay(rows, LOW)
        self.assertEqual(result["status"], "unresolved")
        self.assertEqual(result["unresolved"], [rows[0][:3]])
        expected = F("-1e-4400")
        display = cert.diagnostic(expected)
        if isinstance(display, dict):
            self.assertEqual(
                F(
                    int(display["numerator_hex"], 16),
                    int(display["denominator_hex"], 16),
                ),
                expected,
            )
        else:
            self.assertEqual(F(display), expected)

    def test_tampering(self):
        for index, x in ((3, "1"), (4, "0"), (5, "-1")):
            rows = deepcopy(self.rows)
            rows[10][index] = x
            result = cert.replay(rows, LOW)
            self.assertEqual(result["status"], "unresolved")
            self.assertEqual(result["unresolved"], [rows[10][:3]])


if __name__ == "__main__":
    unittest.main()
