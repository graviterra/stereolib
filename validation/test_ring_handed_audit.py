"""Check pseudoscalar reduction and identify the two proper classes per chiral shape."""

import sys
import unittest
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import ring_handed_audit as h

r = h.r


class Handedness(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.report = h.audit()

    def test_all_orientations(self):
        proper_classes = set()
        signs = self.report["sign_by_canonical_word"]
        self.assertEqual((signs[107], signs[151]), (0, -1))
        for w in range(4096):
            u = h.u.canonical(w)
            sign = signs[u] * (1 if h.proper(w) == h.proper(u) else -1)
            decoded = h.identify(u, sign, self.report)
            self.assertEqual(decoded, h.proper(w))
            proper_classes.add(decoded)
        self.assertEqual(len(proper_classes), 192)
        with self.assertRaises(ValueError):
            h.identify(107, 1, self.report)

    def test_four_site_formula(self):
        p = [
            (r.constant(x), r.constant(y), r.constant(z))
            for x, y, z in ((0, 0, 0), (2, 0, 1), (1, 3, 2), (3, 4, 5), (5, 0, 0))
        ]
        expected = r.ZERO
        for i, j in combinations(range(len(p)), 2):
            for k, l in permutations(set(range(len(p))) - {i, j}, 2):
                v = r.dot(
                    r.minus(p[i], p[j]),
                    r.cross(r.minus(p[k], p[i]), r.minus(p[l], p[j])),
                )
                for a, b in [(k, i), (i, j), (j, l)]:
                    v = r.mul(v, r.sq(r.squared(p[a], p[b])))
                expected = r.add(expected, v)
        self.assertNotEqual(expected, r.ZERO)
        self.assertEqual(h.pseudoscalar(p[::-1]), expected)
        self.assertEqual(
            h.pseudoscalar([r.mirror(x) for x in p]), r.scale(-1, expected)
        )

    def test_full_frame_beyond_triples(self):
        coefficients = self.report["coefficient_numerators"]
        value = h.pseudoscalar(r.ideal(151))
        self.assertEqual(value, h.evaluate(151, coefficients))
        self.assertEqual(r.sign(value), -1)
        self.assertEqual(h.pseudoscalar(r.ideal(107)), r.ZERO)


if __name__ == "__main__":
    unittest.main()
