"""Independent checks of junction prototypes and integer angular certificates."""

import json
import math
import subprocess
import sys
import unittest
from fractions import Fraction as F
from itertools import combinations, pairwise, product
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_hinge_audit as h
from tools import ring_subdivision_audit as s


def expanded(data):
    """Build the actual drawing, preserving every internal site."""
    nxt = data["n"]
    bonds = {}
    for a, b, links in data["chains"]:
        sites = [a, *range(nxt, nxt + len(links) - 1), b]
        nxt += len(links) - 1
        for (i, j), link in zip(pairwise(sites), links, strict=True):
            bonds[h.pair(i, j)] = h.fixed(F(link))
    return nxt, bonds


class SubdivisionTests(unittest.TestCase):
    def test_cli_input_errors(self):
        tool = ROOT / "tools" / "ring_subdivision_audit.py"
        with TemporaryDirectory() as directory:
            path = Path(directory) / "request.json"
            for body, options in (
                (None, []),
                ("{", []),
                ('{"n":2,"chains":[[0,1,[0,1]]]}', []),
                ('{"n":2,"chains":[[0,1,[1,1]]]}', ["--bridge-error", "1/0"]),
            ):
                with self.subTest(body=body, options=options):
                    if body is not None:
                        path.write_text(body)
                    run = subprocess.run(
                        [sys.executable, "-B", tool, *options, path],
                        capture_output=True,
                        text=True,
                        check=False,
                        timeout=10,
                    )
                    self.assertEqual(run.returncode, 2, run.stderr)
                    self.assertIn("error:", run.stderr)
                    self.assertNotIn("Traceback", run.stderr)
                    self.assertFalse(run.stdout)

    def checked(self, data, coordinates=False):
        report = s.analyze(data, coordinates)
        self.assertEqual(report["status"], "feasible")
        delta = F(report["perturbation_radius"])
        self.assertGreater(delta, 0)
        slots = {}
        for part in report["components"]:
            coords = s.centers(part["prototype"])
            for x, k in part["slots"]:
                self.assertNotIn(x, slots)
                slots[x] = (coords[k], F(part["scale2"]))
        self.assertEqual(set(slots), set(range(data["n"])))
        intervals = {}
        for a, b, links in data["chains"]:
            # Compute the chain reach by iterating binary triangle projections.
            w = h.fixed(F(links[0]))
            for x in links[1:]:
                w = w.series(h.fixed(F(x)))
            e = h.pair(a, b)
            intervals[e] = intervals[e].meet(w) if e in intervals else w
        for i, j, lower, square, upper in report["chords_lo_d2_hi"]:
            lo, d2, hi = F(lower), F(square), F(upper)
            self.assertEqual(intervals.pop((i, j)), h.Window(lo, hi, True, True))
            self.assertLess((lo + 2 * delta) ** 2, d2)
            self.assertGreater((hi - 2 * delta) ** 2, d2)
            p, side = slots[i]
            q, other = slots[j]
            self.assertEqual(side, other)
            self.assertAlmostEqual(math.dist(p, q) ** 2, float(d2 / side))
        self.assertFalse(intervals)
        if coordinates:
            n, bonds = expanded(data)
            x = report["floating"]["xyz"]
            self.assertEqual(n, len(set(x)))
            self.assertEqual(n, report["sites"])
            self.assertEqual(len(bonds), report["bonds"])
            for (a, b), w in bonds.items():
                self.assertAlmostEqual(math.dist(x[a], x[b]), float(w.lo), places=11)
            self.assertEqual(
                report["floating"]["incident_pairs"] + report["floating"]["skew_pairs"],
                math.comb(len(bonds), 2),
            )
        return report

    def test_domain(self):
        self.checked({"n": 0, "chains": []}, True)
        self.checked({"n": 4, "chains": []}, True)
        for rows in (
            [[1, 1, [1, 1]]],
            [[0, 1, [1]]],
            [[1, 2, [1, 1]]],
            [[0, 1, [False, 2]]],
            [[0, 1, [0, 1]]],
            [[0, 1, [1, 1]]] * 5,
        ):
            with self.assertRaises(ValueError):
                s.analyze({"n": 2, "chains": rows})
        self.checked(json.loads('{"n":2,"chains":[[0,1,[1.1,"3/2"]]]}', parse_float=F))

    def test_all_five_junction_graphs(self):
        pairs = list(combinations(range(5), 2))
        for mask in range(1 << 10):
            chains = [[a, b, [1, 1]] for i, (a, b) in enumerate(pairs) if mask >> i & 1]
            self.checked({"n": 5, "chains": chains})

    def test_k5_oct_and_long_edge(self):
        for e in [None, *combinations(range(5), 2)]:
            chains = [
                [a, b, [1, "29/10"] if e == (a, b) else [1, 1]]
                for a, b in combinations(range(5), 2)
            ]
            obj = {"n": 5, "chains": chains}
            self.assertEqual(h.peel(*expanded(obj)).status, "core")
            r = self.checked(obj, True)
            self.assertEqual(
                r["components"][0]["prototype"], "bipyramid" if e else "octahedron"
            )
            self.assertEqual(r["floating"]["skew_pairs"], 150)
        # Equality at L = 2t/3 uses the strict upper bound on the long pair.
        chains[0][2] = [1, 2]
        chains[-1][2] = [1, 1]
        r = self.checked({"n": 5, "chains": chains}, True)
        self.assertEqual(r["components"][0]["prototype"], "bipyramid")

    def test_bridge_angular_extremum(self):
        ans = s.angular()
        self.assertEqual(ans["max_abs_cosine_error"], "20/57")
        self.assertEqual(
            (ans["unit_bonds"], ans["incident_pairs"], ans["skew_pairs"]), (20, 40, 150)
        )
        self.assertCountEqual(
            [F(c) for c in ans["bridge_cosines"]], [F(-39, 57)] * 4 + [F(1, 57)] * 6
        )
        self.assertCountEqual(
            [F(d) for d in ans["squared_distances"]],
            [F(192, 57)] * 4 + [F(112, 57)] * 6,
        )
        x = ans["floating"]["xyz"]
        for k, (i, j) in enumerate(combinations(range(5), 2), 5):
            v = h.sub(x[i], x[k])
            w = h.sub(x[j], x[k])
            self.assertAlmostEqual(abs(h.dot(v, w) + 1 / 3), 20 / 57)
        # Independent exact reduction to integers modulo 10007. A nonzero
        # image proves the original determinant in Z[√3] was nonzero.
        p, r = 10007, 1477
        self.assertEqual((r * r - 3) % p, 0)
        coords = s.angular_points(r)
        links = [(a, k) for k, e in enumerate(combinations(range(5), 2), 5) for a in e]
        for a, b in links:
            v = h.sub(coords[a], coords[b])
            self.assertEqual(h.dot(v, v) % p, 228)
        for (a, b), (c, d) in combinations(links, 2):
            u = h.sub(coords[a], coords[b])
            v = h.sub(coords[c], coords[d])
            w = h.cross(u, v)
            if a == c or b == d:
                self.assertTrue(any(t % p for t in w))
            else:
                self.assertNotEqual(h.dot(w, h.sub(coords[a], coords[c])) % p, 0)

    def test_sharp_uniform_threshold(self):
        for q, scale in product((2, 3, 4, 8, 31), (F(1), F(2, 7))):
            for sign in (-1, 0, 1):
                ratio = 2 * q - 1 + sign * F(1, 10**38)
                obj = {
                    "n": 2,
                    "chains": [
                        [0, 1, [scale] * q],
                        [1, 0, [scale * ratio] + [scale] * (q - 1)],
                    ],
                }
                result = self.checked(obj) if sign < 0 else s.analyze(obj)
                self.assertEqual(result["uniform_guarantee"], sign < 0)
                self.assertEqual(
                    result["status"], "feasible" if sign < 0 else "infeasible"
                )
                self.assertEqual(h.peel(*expanded(obj)).status, result["status"])
                if sign == 0:
                    self.assertEqual(
                        result["empty_open_interval"], [str(scale * q)] * 2
                    )
        # Failure of the ratio alone cannot reject a particular assignment.
        self.checked({"n": 2, "chains": [[0, 1, [1, 1000]]]}, True)
        r = s.analyze({"n": 3, "chains": [[0, 1, [1, 1000]], [1, 2, [1, 1]]]})
        self.assertEqual(r["status"], "unresolved")

    def test_angular_threshold_all_components(self):
        # Interleave and reverse labels so the fixed witness must be remapped.
        edges = list(combinations((8, 0, 3, 5, 7), 2)) + list(
            combinations((1, 2, 4, 6, 9), 2)
        )
        edges += [(10, 11)] * 4 + list(product(range(12, 15), range(15, 18)))
        obj = {"n": 19, "chains": [[b, a, [1, 1]] for a, b in reversed(edges)]}
        bound = F(20, 57)
        below = s.bridge_angles(obj, bound - F(1, 10**36))
        self.assertEqual(below["status"], "infeasible")
        self.assertEqual(set(below["K5"]), {8, 0, 3, 5, 7})
        for error in (bound, F(2, 5)):
            result = s.bridge_angles(obj, error, True)
            self.assertEqual(result["status"], "feasible")
            pts = result["floating"]["xyz"]
            self.assertEqual(len(set(pts)), 19 + len(edges))
            self.assertAlmostEqual(
                result["floating"]["max_abs_cosine_error"], float(bound)
            )
            for x, (i, j, _) in enumerate(obj["chains"], 19):
                self.assertAlmostEqual(math.dist(pts[i], pts[x]), 1)
                self.assertAlmostEqual(math.dist(pts[j], pts[x]), 1)
                self.assertLessEqual(
                    abs(4 / 3 - math.dist(pts[i], pts[j]) ** 2 / 2),
                    float(error) + 1e-12,
                )

    def test_zero_angular_obstruction(self):
        obj = {
            "n": 6,
            "chains": [[a, b, [1, 1]] for a, b in product(range(3), range(3, 6))],
        }
        rejected = s.bridge_angles(obj, F(0))
        self.assertEqual(rejected["status"], "infeasible")
        self.assertEqual(rejected["K3_3"], [(3, 4, 5), [0, 1, 2]])
        self.assertEqual(s.bridge_angles(obj, F(1, 10**70))["status"], "feasible")
        self.assertIn("floating", s.bridge_angles(obj, F(1, 200), True))
        obj["chains"].pop()
        accepted = s.bridge_angles(obj, F(0), True)
        self.assertEqual(accepted["status"], "feasible")
        self.assertIn("Theorem 1", accepted["components"][0]["theorem"])
        self.assertIn("coordinates_unavailable", accepted)
        self.assertNotIn("floating", accepted)
        parallel = {"n": 2, "chains": [[0, 1, [1, 1]]] * 4}
        self.assertIn("floating", s.bridge_angles(parallel, F(0), True))
        with self.assertRaises(ValueError):
            s.bridge_angles(parallel, F(-1))
        with self.assertRaises(ValueError):
            s.bridge_angles({"n": 2, "chains": [[0, 1, [1, 2]]]}, F(1))

    def test_zero_external_theorems_and_multiplicity(self):
        # A cubic prism with repeated rungs has degree four counting chains.
        # Count each pair once on the simple graph and keep every bridge atom.
        m = 512
        prism = [(k + i, k + (i + 1) % m) for k in (0, m) for i in range(m)]
        prism += [(i, m + i) for i in range(m)] + [(m + i, i) for i in range(m)]
        # K5 minus one edge, disconnected from the prism and a single isolate.
        first = 2 * m
        almost = list(combinations(range(first, first + 5), 2))[1:]
        obj = {"n": first + 6, "chains": [[a, b, [1, 1]] for a, b in prism + almost]}
        r = s.bridge_angles(obj, F(0), True)
        self.assertEqual(r["status"], "feasible")
        cubic, house, isolate = r["components"]
        self.assertEqual(cubic["distinct_edges"], 3 * m)
        self.assertEqual(cubic["simple_max_degree"], 3)
        self.assertIn("Frankl", cubic["theorem"])
        self.assertEqual(house["distinct_edges"], 9)
        self.assertEqual(house["simple_max_degree"], 4)
        self.assertIn("House", house["theorem"])
        self.assertEqual(isolate["prototype"], "tetrahedron")
        self.assertIn("Parallel", r["external_scope"])
        self.assertEqual(r["sites"], first + 6 + 4 * m + 9)
        self.assertIn("coordinates_unavailable", r)
        self.assertNotIn("floating", r)

    def test_zero_unknown_and_obstruction_precedence(self):
        # Ten distinct edges and simple maximum degree four. The complement
        # is a connected path, so it cannot split over the sides of K3,3.
        ten = [(a, b) for a, b in combinations(range(6), 2) if b > a + 1]
        self.assertEqual(len(ten), 10)
        obj = {"n": 11, "chains": [[a, b, [1, 1]] for a, b in ten]}
        r = s.bridge_angles(obj, F(0))
        self.assertEqual(r["status"], "unresolved")
        self.assertEqual(set(r["components"][0]), set(range(6)))
        obj["chains"].extend([a, b, [1, 1]] for a, b in combinations(range(6, 11), 2))
        rejected = s.bridge_angles(obj, F(0))
        self.assertEqual(rejected["status"], "infeasible")
        self.assertEqual(set(rejected["K5"]), set(range(6, 11)))
        # A forbidden K3,3 remains forbidden with an extra incident edge.
        graph = list(product(range(3), range(3, 6))) + [(0, 6)]
        rejected = s.bridge_angles(
            {"n": 7, "chains": [[a, b, [1, 1]] for a, b in graph]}, F(0)
        )
        self.assertEqual(rejected["status"], "infeasible")
        self.assertIn("K3_3", rejected)

    def test_regular_cut_parallel_and_disconnected(self):
        # Two K5-minus-edge blocks with the missing endpoints joined to a cut vertex.
        cut = []
        for i in (0, 5):
            cut.extend(
                (a, b)
                for a, b in combinations(range(i, i + 5), 2)
                if (a, b) != (i, i + 1)
            )
            cut.extend(((i, 10), (i + 1, 10)))
        edges = cut + [(11, 12)] * 4
        chains = [
            [a, b, [1, "7/5", 1] if k % 2 else [1, 2]] for k, (a, b) in enumerate(edges)
        ]
        self.checked({"n": 14, "chains": chains}, True)

    def test_circulant(self):
        n = 1024
        # Connected 4-regular graph. The old degree-two procedure stops at
        # the entire junction graph, even after all bridge sites are peeled.
        chains = [[i, (i + d) % n, [1, "5/4"]] for i in range(n) for d in (1, 2)]
        obj = {"n": n, "chains": chains}
        result = self.checked(obj)
        self.assertEqual((result["sites"], result["bonds"]), (3 * n, 4 * n))
        self.assertEqual(len(h.peel(*expanded(obj)).core), 2 * n)


if __name__ == "__main__":
    unittest.main()
