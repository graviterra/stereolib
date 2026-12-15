"""Exact packing checks, including equality, collisions and straight bends."""

import json
import sys
import unittest
from fractions import Fraction as F
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_packing_audit as p

K33 = ROOT / "docs/papers/ring-motion-manuscript/packing/k33.json"


def triangle():
    return {
        "scale": 1,
        "junctions": [[0, 0, 0], [1, 0, 0]],
        "bridges": [[0, 1, [0, 1, 0]]],
        "delta": "5/6",
        "clearance_squared": 1,
    }


class PackingTests(unittest.TestCase):
    def test_k33(self):
        data = json.loads(K33.read_text())
        self.assertEqual(
            sorted((i, j) for i, j, _ in data["bridges"]),
            list(product(range(3), range(3, 6))),
        )
        result = p.audit(data)
        self.assertEqual(result["sites"], 15)
        self.assertEqual(result["junctions"], 6)
        self.assertEqual(result["unit_bonds"], 18)
        self.assertEqual(result["nonbonded_pairs"], 87)
        self.assertEqual(result["pairs_at_clearance"], 0)
        self.assertIsNone(result["junction_delta"])
        with self.assertRaisesRegex(ValueError, "junction bend"):
            p.audit(dict(data, junction_delta=data["delta"]))
        self.assertEqual(result["clearance_squared"], "1000000000703/1000000000000")
        self.assertEqual(result["delta"], "60286133/1000000000")
        worst = F(3617167959520352877797, 60000000000000000000000)
        self.assertEqual(F(result["max_bridge_abs_cosine_error"]), worst)
        p.audit(dict(data, delta=str(worst)))
        with self.assertRaisesRegex(ValueError, "cosine tolerance"):
            p.audit(dict(data, delta=str(worst - F(1, 10**30))))
        with self.assertRaisesRegex(ValueError, "pair 0,1"):
            p.audit(dict(data, clearance_squared="1.000000000704"))

    def test_all_angles(self):
        data = json.loads(K33.with_name("k33-all-angles.json").read_text())
        self.assertEqual(
            sorted((i, j) for i, j, _ in data["bridges"]),
            list(product(range(3), range(3, 6))),
        )
        result = p.audit(data)
        self.assertEqual(result["junction_bends"], 18)
        self.assertEqual(result["bridges"], 9)
        self.assertEqual(result["junction_delta"], result["delta"])
        self.assertEqual(F(result["delta"]), F("0.298263852219"))
        self.assertEqual(result["nonbonded_pairs"], 87)
        self.assertEqual(result["pairs_at_clearance"], 0)
        self.assertGreater(F(result["clearance_squared"]), 1)
        with self.assertRaisesRegex(ValueError, "junction bend"):
            p.audit(dict(data, junction_delta="0.29826385221"))

    def test_rational_roots_against_direct_coordinates(self):
        eps = F(1, 10**35)
        for a, b, u, v in product(range(3), range(3), (-2, 1), (-1, 2)):
            x = p.Site((F(1), F(0), F(3)), (F(u), F(1), F(0)), F(a * a))
            y = p.Site((F(3), F(1), F(0)), (F(v), F(2), F(1)), F(b * b))
            d2 = F((a * u - b * v - 2) ** 2 + (a - 2 * b - 1) ** 2 + (3 - b) ** 2)
            for shift in (-1, 0, 1):
                self.assertEqual(p.compare_squared(x, y, d2 + shift * eps), -shift)

    def test_dependent_and_independent_radicals(self):
        e = (F(1), F(0), F(0))
        x = p.Site(p.ZERO, e, F(2))
        y = p.Site(e, p.mul(e, F(1, 2)), F(8))
        self.assertEqual(p.compare_squared(x, y, F(1)), 0)
        z = p.Site(p.ZERO, p.mul(e, F(-1)), F(3))
        # (sqrt(2) + sqrt(3))² = 5 + 2 sqrt(6)
        self.assertEqual(p.compare_squared(x, z, F("9.89")), 1)
        self.assertEqual(p.compare_squared(x, z, F("9.90")), -1)
        for r in (F(2), F(3)):
            a = p.Site(p.ZERO, e, r)
            b = p.Site(e, e, F(5))
            # 1 + sqrt(5) - sqrt(r) lies strictly between 1 and 2.
            self.assertEqual(p.compare_squared(a, b, F(1)), 1)
            self.assertEqual(p.compare_squared(b, a, F(4)), -1)

    def test_parallel_edges_and_exact_contact(self):
        data = triangle()
        self.assertEqual(p.audit(data)["pairs_at_clearance"], 1)
        data["bridges"].append([1, 0, [0, -3, 0]])
        self.assertEqual(p.audit(data)["unit_bonds"], 4)
        self.assertEqual(p.audit(dict(data, junction_delta="1/6"))["junction_bends"], 2)
        with self.assertRaisesRegex(ValueError, "junction bend"):
            p.audit(dict(data, junction_delta=str(F(1, 6) - F(1, 10**40))))
        data["bridges"][1] = [1, 0, [9, 7, 0]]
        with self.assertRaisesRegex(ValueError, "pair 2,3"):
            p.audit(data)

    def test_isolated_site_on_bridge(self):
        data = triangle()
        data["junctions"].append([0, 1, 0])
        with self.assertRaisesRegex(ValueError, "pair 2,3"):
            p.audit(data)

    def test_straight_junction(self):
        data = triangle()
        data["junctions"] = [[0, 0, 0], [1, 1, 0], [-1, -1, 0]]
        data["bridges"] = [[0, 1, [1, 0, 0]], [0, 2, [-1, 0, 0]]]
        with self.assertRaisesRegex(ValueError, "straight bend"):
            p.audit(data)

    def test_input_rejection(self):
        for change in (
            {"scale": True},
            {"scale": 0},
            {"delta": 0.9},
            {"delta": "1/0"},
            {"delta": -1},
            {"junction_delta": -1},
            {"junction_delta": None},
            {"junction_delta": 0.1},
            {"clearance_squared": "0.9"},
            {"clearance": 1},
            {"junctions": [[0, 0, 0], [0, 0, 0]]},
            {"junctions": [[0, 0, 0], [2, 0, 0]]},
            {"junctions": [[0, 0, 0], [1, 0.0, 0]]},
            {"bridges": [[0, 1, [1, 0, 0]]]},
            {"bridges": [[0, 1, [1, 2]]]},
            {"bridges": [[0, 0, [0, 1, 0]]]},
            {"bridges": [[0, 2, [0, 1, 0]]]},
            {"bridges": [[0, True, [0, 1, 0]]]},
        ):
            with self.subTest(change=change), self.assertRaises(ValueError):
                p.audit(dict(triangle(), **change))


if __name__ == "__main__":
    unittest.main()
