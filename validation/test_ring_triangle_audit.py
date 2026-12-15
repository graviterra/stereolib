"""Exercise the unlabelled all-atom distance and triangle comparison."""

import sys
import unittest
from itertools import pairwise, permutations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_triangle_audit as a


class RingTriangles(unittest.TestCase):
    def test_exact_shapes(self):
        report = a.audit(True)
        self.assertTrue(report["exhaustive_triangle_check"])
        self.assertEqual(report["equal_pair_histogram_size"], 23220)
        self.assertEqual(report["equal_unordered_triangle_histogram_size"], 1656360)
        self.assertEqual(report["isolated_length_ticks"], 7263222900730)
        first, second = report["poses"]
        for row, n, m in [(first, 2, 10301574), (second, 1, 10301556)]:
            self.assertEqual(row["isolated_graph"]["paths_on_four_sites"], n)
            self.assertEqual(row["contact_graph"]["edges"], 5022)
            self.assertEqual(row["contact_graph"]["triangles"], 56094)
            self.assertEqual(row["contact_graph"]["paths_on_four_sites"], m)
            self.assertEqual(
                row["minimum_length_ticks_at_least_three_bonds"]["HH"], 1949193495892
            )

    def test_deck_without_a_common_alignment(self):
        x, y = a.SUPPORTS
        for i, k, r in product(range(12), (1, -1), (False, True)):
            self.assertFalse(
                all(((j in x) != r) == ((i + k * j) % 12 in y) for j in range(12))
            )
        self.assertEqual(a.triple_identity(), (0, 6, 6, 6, 6, 6, 4, 6, 6, 6, 6, 6))

    def test_path_formula(self):
        # A triangle, then the same triangle with two pendant edges.
        for e in ([(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 2), (2, 0), (2, 3), (0, 4)]):
            links = set(e) | {(j, i) for i, j in e}
            count = sum(
                all(x in links for x in pairwise(t)) for t in permutations(range(5), 4)
            )
            self.assertEqual(a.path_counts(e)["paths_on_four_sites"] * 2, count)


if __name__ == "__main__":
    unittest.main()
