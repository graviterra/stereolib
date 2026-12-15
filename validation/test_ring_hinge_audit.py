"""Independent simple-path, graph-minor and geometric checks for hinge peeling."""

import sys
import unittest
from fractions import Fraction as F
from itertools import combinations, pairwise, permutations, product
from math import dist
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_hinge_audit as h


def strict_cycles(n: int, edges: h.Graph) -> bool:
    """All simple cycles, independent of shortest paths and peeling."""
    for (a, b), w in edges.items():
        interior = [i for i in range(n) if i not in (a, b)]
        for k in range(1, n - 1):
            for row in permutations(interior, k):
                path = (a, *row, b)
                detour = [h.pair(i, j) for i, j in pairwise(path)]
                if (
                    all(e in edges for e in detour)
                    and sum(edges[e].hi for e in detour) <= w.lo
                ):
                    return False
    return True


def obstruction5(edges: h.Graph) -> bool:
    """A K4 minor on <=5 vertices is a K4 or requires one contraction."""
    for quad in combinations(range(5), 4):
        if all(e in edges for e in combinations(quad, 2)):
            return True
    for a, b in edges:
        others = [x for x in range(5) if x not in (a, b)]
        if all(e in edges for e in combinations(others, 2)) and all(
            h.pair(a, x) in edges or h.pair(b, x) in edges for x in others
        ):
            return True
    return False


class HingeTests(unittest.TestCase):
    def verify(self, n: int, edges: h.Graph, ans: h.Decision) -> None:
        lengths = ans.lengths()
        self.assertEqual(sorted(x.vertex for x in ans.trace), list(range(n)))
        self.assertTrue(all(type(v) is F for v in lengths.values()))
        self.assertTrue(all(w.contains(lengths[e]) for e, w in edges.items()))
        for step in ans.trace:
            if len(step.neighbors) == 2:
                x = step.vertex
                i, j = step.neighbors
                u, v, d = lengths[h.pair(x, i)], lengths[h.pair(x, j)], lengths[i, j]
                self.assertLess(abs(u - v), d)
                self.assertLess(d, u + v)

    def test_empty_parallel_and_input(self):
        self.assertEqual(h.peel(0, {}).lengths(), {})
        self.assertEqual(h.peel(2, {(1, 1): h.fixed(1)}).status, "infeasible")
        for data in (
            {"n": 2, "edges": [[1, 2, 1]]},
            {"n": -1, "edges": []},
            {"n": 2, "edges": [[0, 1, False]]},
            {"n": 2, "edges": [[0, 1, 2, 3, 0, 1]]},
        ):
            with self.assertRaises(ValueError):
                h.parse(data)
        n, d = h.parse({"n": 3, "edges": [[0, 1, 2, 3], [1, 0, "3", "4"]]})
        self.assertEqual(h.peel(n, d).lengths(), {(0, 1): F(3)})
        n, d = h.parse({"n": 3, "edges": [[0, 1, 2, 3, False, True], [1, 0, "3", "4"]]})
        self.assertEqual(h.peel(n, d).status, "infeasible")

    def test_exact_open_ends(self):
        narrow = F(1, 10**50)
        for a, b, c in ((1, 1, 2), (1, 2, 1), (2, 1, 1)):
            d = {(0, 1): h.fixed(a), (1, 2): h.fixed(b), (0, 2): h.fixed(c)}
            self.assertEqual(h.peel(3, d).status, "infeasible")
            d[0, 1] = h.Window(a - narrow, a + narrow, True, True)
            self.verify(3, d, h.peel(3, d))
        g = {
            (0, 1): h.Window(F(-5), F(1), False, True),
            (0, 2): h.Window(F(2), F(3), True, False),
        }
        self.verify(4, g, h.peel(4, g))
        self.assertFalse(h.Window(F(-1), F(0)).valid())

    def test_all_four_site_schedules(self):
        # 4^6 labelled inputs including intervals and exact equalities.
        es = list(combinations(range(4), 2))
        ws = (None, h.fixed(1), h.fixed(2), h.Window(F(2), F(3), True, False))
        for assignment in product(ws, repeat=6):
            d = {e: w for e, w in zip(es, assignment, strict=True) if w is not None}
            ok = strict_cycles(4, d)
            self.assertEqual(h.critical(d)[0] < 0, ok)
            answer = h.peel(4, d)
            if len(d) < 6:
                self.assertEqual(answer.status == "feasible", ok, d)
                if ok:
                    self.verify(4, d, answer)
            else:
                self.assertEqual(answer.status, "core")

    def test_all_five_site_graphs(self):
        es = list(combinations(range(5), 2))
        cores = 0
        for mask in range(1 << len(es)):
            g = {e: h.fixed(1) for i, e in enumerate(es) if mask >> i & 1}
            if obstruction5(g):
                cores += 1
                groups = h.minor(5, g)
                bad = h.obstruct(5, g, groups)
                self.assertTrue(strict_cycles(5, bad))
                self.assertIsNotNone(h.diagonals(bad, groups))
                self.assertEqual(h.peel(5, g).status, "core")
            else:
                self.verify(5, g, h.peel(5, g))
                d = {e: h.fixed(1 + ((mask >> i) + i) % 5) for i, e in enumerate(g)}
                self.assertEqual(h.peel(5, d).status == "feasible", strict_cycles(5, d))
        self.assertEqual(cores, 111)

    def test_hidden_k4(self):
        for n, g in [
            (4, {e: h.fixed(1) for e in combinations(range(4), 2)}),
            (
                8,
                {
                    h.pair(i, i ^ (1 << k)): h.fixed(1)
                    for i in range(8)
                    for k in range(3)
                },
            ),
        ]:
            a = h.analyze(n, g, counterexample=True)
            self.assertEqual(
                h.threshold(n, g)["scope"], "strict cycle inequalities only"
            )
            self.assertEqual(a["status"], "core")
            rows = a["synthetic_infeasible_assignment"]["edges"]
            _, bad = h.parse({"n": n, "edges": rows})
            self.assertLess(h.critical(bad)[0], 0)
            conflict = h.analyze(n, bad, counterexample=True)
            self.assertEqual(conflict["status"], "infeasible")
            self.assertIn("quadrilateral", conflict)
            # Replaying a generated assignment can reproduce that same metric.
            self.assertEqual(conflict["synthetic_infeasible_assignment"]["edges"], rows)

    def test_error_boundary(self):
        # A 1,1,1,2 cycle tolerates every relative error strictly below 1/5.
        g = {
            (0, 1): h.fixed(1),
            (1, 2): h.fixed(1),
            (2, 3): h.fixed(1),
            (0, 3): h.fixed(2),
        }
        self.assertEqual(h.critical(g), (F(-1, 5), (0, 3)))
        self.assertEqual(h.threshold(4, g)["every_assignment_iff_t_less_than"], "1/5")
        self.assertEqual(h.threshold(4, g)["scope"], "spatial")
        for t, ok in [(F(19, 100), True), (F(1, 5), False)]:
            f = {
                e: h.fixed(w.lo * (1 + t if e == (0, 3) else 1 - t))
                for e, w in g.items()
            }
            self.assertEqual(h.peel(4, f).status == "feasible", ok)
        g[0, 3] = h.fixed(5)
        self.assertEqual(h.critical(g), (F(1, 4), (0, 3)))
        self.assertEqual(h.threshold(4, g)["some_assignment_iff_t_greater_than"], "1/4")
        for t, ok in [(F(1, 4), False), (F(26, 100), True)]:
            f = {e: h.Window(w.lo * (1 - t), w.lo * (1 + t)) for e, w in g.items()}
            self.assertEqual(h.peel(4, f).status == "feasible", ok)

    def test_floating_poses(self):
        for row in h.fixtures():
            if row["status"] == "core":
                continue
            p = row["floating"]["xyz"]
            self.assertEqual(len(set(p)), len(p))
            edges = row["lengths_with_fill"]
            for i, j, d in edges:
                self.assertAlmostEqual(dist(p[i], p[j]), float(F(d)))
            for i, j, k in combinations(range(len(p)), 3):
                normal = h.cross(h.sub(p[i], p[j]), h.sub(p[i], p[k]))
                self.assertGreater(h.dot(normal, normal), 1e-20)
            for (i, j, _), (k, l, _) in combinations(edges, 2):
                if len({i, j, k, l}) == 4:
                    a, b = h.sub(p[i], p[j]), h.sub(p[k], p[l])
                    self.assertGreater(
                        abs(h.dot(h.cross(a, b), h.sub(p[i], p[l]))), 1e-10
                    )
                    self.assertGreater(abs(h.dot(a, b)), 1e-10)


if __name__ == "__main__":
    unittest.main()
