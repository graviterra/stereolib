"""Exact checks for the five-scalar packing obstruction."""

import sys
import unittest
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_packing_lower as p


class PackingLowerTests(unittest.TestCase):
    def test_interval_corners(self):
        scale = p.SCALE
        positive = p.Interval(scale // 3, scale + 7)
        values = (positive, p.Interval(-scale, -1), p.Interval(-13, 7), p.ZERO)

        def ends(a):
            return (Fraction(a.lo, scale), Fraction(a.hi, scale))

        for a, b in product(values, repeat=2):
            for x, y in product(ends(a), ends(b)):
                for result, point in (
                    (a + b, x + y),
                    (a - b, x - y),
                    (a * b, x * y),
                    (a / positive, x / ends(positive)[0]),
                    (a / positive, x / ends(positive)[1]),
                ):
                    lo, hi = ends(result)
                    self.assertLessEqual(lo, point)
                    self.assertLessEqual(point, hi)
        with self.assertRaises(ValueError):
            _ = positive / p.ZERO
        with self.assertRaises(ValueError):
            p.Interval(1, -1)
        with self.assertRaises(ValueError):
            p.Interval(-1, 1).sqrt()

    def test_sqrt_and_width(self):
        for a in (p.ZERO, p.ONE, p.TWO, p.L, p.U, p.Interval(1, 19)):
            b = a.sqrt()
            self.assertLessEqual(b.lo**2, a.lo * p.SCALE)
            self.assertGreaterEqual(b.hi**2, a.hi * p.SCALE)
        self.assertEqual(p.ONE.sqrt(), p.ONE)
        self.assertTrue(241 * p.SCALE < 1000 * p.W.lo < 1000 * p.W.hi < 242 * p.SCALE)

        def polynomial(n):
            w = Fraction(n, p.SCALE)
            return 81 * w**4 - 4751 * w**2 + 276

        self.assertGreater(polynomial(p.W.lo), 0)
        self.assertLess(polynomial(p.W.hi), 0)

    def test_critical_equalities(self):
        def contains_zero(a):
            self.assertLessEqual(a.lo, 0)
            self.assertGreaterEqual(a.hi, 0)

        def gap(t):
            x = p.length(p.ONE, p.L, p.U)
            y = p.length(t, p.L, p.U)
            return p.dot(p.ONE, t, p.L, p.L, p.U) / (x * y)

        def half(t):
            rho = (p.ONE - p.U / p.FOUR).sqrt()
            return (t - p.W) / (p.FOUR * rho * p.length(t, p.L, p.U))

        a, b = half(p.ONE), half(p.T)
        contains_zero(gap(p.ONE) + gap(p.T))
        contains_zero(gap(p.T) - a * b + p.sine(a) * p.sine(b))
        self.assertGreater((a * b - gap(p.T)).lo, 0)
        self.assertGreater(gap(p.T).lo, 0)
        self.assertLess(gap(p.T).hi * 8, p.SCALE)

    def test_derivative_signs(self):
        box = p.local_region()
        first, second = zip(*(p.partials(box, i) for i in range(5)))
        for derivatives, signs in ((first, "++++-"), (second, "+-++-")):
            for derivative, sign in zip(derivatives, signs):
                self.assertGreater(derivative.lo if sign == "+" else -derivative.hi, 0)
        # A box reaching large radii must not silently use unclipped derivatives.
        with self.assertRaises((ValueError, ArithmeticError)):
            p.check_derivatives((p.RADIUS, p.RADIUS, p.SPAN, p.SPAN, p.SPAN))

    def test_split_and_unresolved(self):
        box = (p.RADIUS, p.RADIUS, p.SPAN, p.SPAN, p.SPAN)
        left, right = p.bisect(box)
        self.assertEqual(left[0].lo, box[0].lo)
        self.assertEqual(left[0].hi, right[0].lo)
        self.assertEqual(right[0].hi, box[0].hi)
        self.assertEqual(left[1:], box[1:])
        self.assertEqual(right[1:], box[1:])
        with self.assertRaisesRegex(ArithmeticError, "unresolved"):
            p.bisect((p.ONE,) * 5)

    def test_full_replay(self):
        result = p.verify()
        self.assertEqual(
            result["leaves"],
            {
                "bridge": 775,
                "budget": 1198,
                "local": 18,
                "order": 2,
            },
        )
        self.assertEqual(result["total"], 1993)


if __name__ == "__main__":
    unittest.main()
