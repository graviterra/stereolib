"""Independent checks of the critical K3,3 placement and its strict margins."""

import sys
import unittest
from decimal import Decimal as D
from decimal import localcontext
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_packing_upper as upper


class PackingUpperTests(unittest.TestCase):
    def test_certificate_and_bounds(self):
        upper.identities()
        report = upper.check(upper.witness())
        self.assertEqual(report["unit_bonds"], 18)
        self.assertEqual(report["nonbonded_contacts"], 5)
        self.assertEqual(report["other_nonbonded_pairs"], 82)
        self.assertEqual(report["bends"], 27)
        scale = report["scale"]
        self.assertGreater(report["other_squared_distance_lower"] * 1000, 1051 * scale)
        self.assertLess(report["bend_squared_span_upper"] * 10000, 39994 * scale)
        with localcontext() as ctx:
            ctx.prec = 70
            delta = ((4751 - 13 * D(133033).sqrt()) / 162).sqrt() / 4
            self.assertLess(report["delta_lower"], delta * scale)
            self.assertGreater(report["delta_upper"], delta * scale)
            self.assertLess(
                abs(81 * (4 * delta) ** 4 - 4751 * (4 * delta) ** 2 + 276), D("1e-62")
            )

    def test_recover_all_close_pairs_from_coordinate_midpoints(self):
        sites = upper.witness()
        scale = 2 * upper.p.SCALE
        xyz = [tuple(x.lo + x.hi for x in site) for site in sites]

        def distance2(i, j):
            return sum((a - b) ** 2 for a, b in zip(xyz[i], xyz[j], strict=True))

        bonds = set()
        for i, j in product(range(3), repeat=2):
            index = 6 + 3 * i + j
            bonds.update({(i, index), (3 + j, index)})
        close = {
            (i, j)
            for i, j in combinations(range(15), 2)
            if distance2(i, j) * 100 <= 101 * scale**2
        }
        self.assertEqual(close - bonds, {(0, 1), (0, 2), (2, 6), (3, 5), (4, 6)})
        self.assertTrue(bonds <= close)
        for pair in close:
            self.assertLess(abs(distance2(*pair) - scale**2) * 10**12, scale**2)
        self.assertLess(abs(27 * distance2(3, 4) - 92 * scale**2) * 10**12, scale**2)
        self.assertLess(distance2(8, 11) * 1000, 1052 * scale**2)
        self.assertGreater(distance2(7, 8) * 10000, 39993 * scale**2)

    def test_reject_missing_or_wrong_sites(self):
        sites = upper.witness()
        with self.assertRaisesRegex(ValueError, "15 sites"):
            upper.check(sites[:-1])
        with self.assertRaisesRegex(ValueError, "wrong bridge span"):
            upper.check([sites[1], sites[0], *sites[2:]])
        x, y, z = sites[6]
        sites[6] = (upper.p.ZERO - x, y, z)
        with self.assertRaisesRegex(ValueError, "missing unit pair"):
            upper.check(sites)

    def test_reject_bad_free_bridge(self):
        sites = upper.witness()
        # Reflect one free direction through the circle centre. Both bonds
        # stay unit but this placement violates the packing inequalities.
        sites[7] = upper.lift(sites[0], sites[4], (0, 0, 1))
        with self.assertRaisesRegex(ValueError, "short pair"):
            upper.check(sites)
        with self.assertRaises(ValueError):
            upper.lift(sites[0], sites[3], (0, 0, 1))


if __name__ == "__main__":
    unittest.main()
