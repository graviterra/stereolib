"""Independent checks of every reported height order or local obstruction."""

import json
import sys
import unittest
from fractions import Fraction as F
from itertools import combinations, pairwise, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_star_audit as star


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def cross(u, v):
    x, y, z = u
    a, b, c = v
    return y * c - z * b, z * a - x * c, x * b - y * a


def fan(rays):
    return {
        "sites": [[0, 0, 0], *map(list, rays)],
        "edges": [[0, i + 1] for i in range(len(rays))],
    }


class StarTests(unittest.TestCase):
    def verify(self, data, passed):
        report = json.loads(json.dumps(star.audit(data)))
        sites = [tuple(map(F, p)) for p in data["sites"]]
        edges = {tuple(sorted(e)) for e in data["edges"]}

        def ray(i, j):
            return tuple(x - y for x, y in zip(sites[j], sites[i], strict=True))

        if not passed:
            self.assertEqual(report["status"], "local_obstruction")
            self.assertNotIn("order", report)
            witness = report["witness"]
            i = report["star"]["site"]
            ids = witness["neighbors"]
            weights = list(map(F, witness["dependence"]))
            self.assertGreaterEqual(len(ids), 2)
            self.assertEqual(len(ids), len(set(ids)))
            self.assertTrue(all(weights))
            direction = tuple(map(F, witness["direction"]))
            for j in ids:
                self.assertIn(tuple(sorted((i, j))), edges)
                self.assertGreater(dot(direction, ray(i, j)), 0)
            for axis in range(3):
                self.assertEqual(dot(weights, [ray(i, j)[axis] for j in ids]), 0)
            return witness["reason"]

        self.assertEqual(report["status"], "verified")
        self.assertEqual(len(report["stars"]), len(sites))
        for i, local in enumerate(report["stars"]):
            self.assertEqual(local["site"], i)
            basis = local["basis"]
            others = [item["neighbor"] for item in local["columns"]]
            neighbors = [b if a == i else a for a, b in edges if i in (a, b)]
            self.assertEqual(sorted(basis + others), sorted(neighbors))
            occupied = set()
            for item in local["columns"]:
                c = list(map(F, item["coefficients"]))
                self.assertTrue(all(v <= 0 for v in c))
                support = {k for k, v in enumerate(c) if v}
                self.assertTrue(support)
                self.assertTrue(occupied.isdisjoint(support))
                occupied.update(support)
                target = ray(i, item["neighbor"])
                for k in range(3):
                    self.assertEqual(dot(c, [ray(i, j)[k] for j in basis]), target[k])
        order = report["order"]
        self.assertEqual(sorted(order), list(range(len(sites))))
        heights = [dot(report["direction"], sites[i]) for i in order]
        self.assertTrue(all(x > y for x, y in pairwise(heights)))
        constrained = {row["site"] for row in report["rows"]}
        self.assertEqual(
            [row["site"] for row in report["rows"]],
            [i for i in order if i in constrained],
        )
        seen = []
        for row in report["rows"]:
            i = row["site"]
            pins = row["pins"]
            rays = [ray(i, j) for j in pins]
            self.assertTrue(1 <= len(pins) <= 3)
            if len(pins) >= 2:
                normal = cross(rays[0], rays[1])
                self.assertTrue(any(normal))
                if len(pins) == 3:
                    self.assertNotEqual(dot(normal, rays[2]), 0)
            for j, w in zip(pins, row["squared_lengths"], strict=True):
                self.assertLess(order.index(i), order.index(j))
                self.assertEqual(F(w), dot(ray(i, j), ray(i, j)))
                seen.append(tuple(sorted((i, j))))
        self.assertEqual(sorted(seen), sorted(edges))

    def test_examples(self):
        for name in ("cube", "octahedral", "sheared"):
            self.verify(star.demo(name), True)
        self.assertEqual(
            self.verify(star.demo("negative"), False), "positive_coefficient"
        )
        self.assertEqual(self.verify(star.demo("shared"), False), "shared_support")
        self.verify(fan([(1, 0, 0), (2, 0, 0)]), False)
        self.verify(fan([(1, 0, 0), (-2, 0, 0), (0, "1/3", 0), (0, 0, "3/5")]), True)
        self.verify({"sites": [], "edges": []}, True)
        self.verify({"sites": [[0, 0, 0], [0, 0, 1]], "edges": []}, True)

    def test_planar_subsets(self):
        # In this eight-ray circle every open semicircle contains at most
        # four consecutive rays. Each consecutive block of four fits.
        rays = [
            (1, 0, 0),
            (1, 1, 0),
            (0, 1, 0),
            (-1, 1, 0),
            (-1, 0, 0),
            (-1, -1, 0),
            (0, -1, 0),
            (1, -1, 0),
        ]
        for mask in range(256):
            selected = [r for i, r in enumerate(rays) if mask >> i & 1]
            passed = all(
                sum(rays[(start + j) % 8] in selected for j in range(4)) <= 2
                for start in range(8)
            )
            with self.subTest(mask=mask):
                self.verify(fan(selected), passed)

    def test_spatial_subsets(self):
        # A hemisphere chooses at most one endpoint per antipodal pair.
        # Every three non-antipodal cube corners are independent. The 16
        # four-corner choices split into two zero-sum tetrahedra and 14
        # sets with an explicit strict separating direction.
        rays = list(product((-1, 1), repeat=3))
        bad = []
        for group in combinations(rays, 4):
            if any(dot(a, b) == -3 for a, b in combinations(group, 2)):
                continue
            self.assertTrue(
                all(dot(cross(a, b), c) for a, b, c in combinations(group, 3))
            )
            if any(map(sum, zip(*group, strict=True))):
                self.assertTrue(
                    any(
                        all(dot(d, r) > 0 for r in group)
                        for d in product((-1, 0, 1), repeat=3)
                    )
                )
                bad.append(set(group))
        self.assertEqual(len(bad), 14)
        for mask in range(256):
            selected = [r for i, r in enumerate(rays) if mask >> i & 1]
            with self.subTest(mask=mask):
                self.verify(fan(selected), not any(b.issubset(selected) for b in bad))

    def test_malformed_input(self):
        for sites, edges in (
            ([[0, 0, 0], ["0", 0, 0]], []),
            ([[1.0, 0, 0]], []),
            ([[True, 0, 0]], []),
            ([["1/0", 0, 0]], []),
            ([[0, 0]], []),
            ([[0, 0, 0]], [[0, 0]]),
            ([[0, 0, 0]], [[0, 1]]),
            ([[0, 0, 0], [1, 1, 1]], [[0, 1], [1, 0]]),
            ([[0, 0, 0], [1, 1, 1]], [[False, 1]]),
        ):
            with self.subTest(sites=sites, edges=edges), self.assertRaises(ValueError):
                star.audit({"sites": sites, "edges": edges})


if __name__ == "__main__":
    unittest.main()
