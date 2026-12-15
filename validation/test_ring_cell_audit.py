"""Independent physical and ordering controls for the deposited host."""

import json
import sys
import unittest
from collections import Counter
from decimal import Decimal as D
from decimal import localcontext
from fractions import Fraction as F
from itertools import combinations
from math import factorial
from pathlib import Path
from unittest.mock import Mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_cell_audit as cell
from tools import ring_star_audit as star


def trig_degrees(degrees):
    # Independent numerical control. Evaluate directly around zero at
    # beta itself, in place of Machin's formula and the cofunction identity.
    pi = D("3.14159265358979323846264338327950288419716939937510582097494")
    x = D(degrees) * pi / D(180)
    return [
        sum((-1) ** i * x ** (2 * i + k) / D(factorial(2 * i + k)) for i in range(30))
        for k in (0, 1)
    ]


def orientation(points, center, neighbors):
    a, b, c = [
        [p - x for p, x in zip(points[i], points[center], strict=True)]
        for i in sorted(neighbors)
    ]
    volume = sum(
        a[k] * (b[(k + 1) % 3] * c[(k + 2) % 3] - b[(k + 2) % 3] * c[(k + 1) % 3])
        for k in range(3)
    )
    return (volume > 0) - (volume < 0)


class CellTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        original = cell.CIF.parent / "structures/cyclodextrin-host-input.json"
        cls.fixture = json.loads(original.read_text())
        cls.payload = json.loads(json.dumps(cell.witness()))
        cls.report = json.loads(json.dumps(cell.audit()))
        cls.points = [[F(x) for x in p] for p in cls.payload["sites"]]

    def test_source_and_coordinate_transform(self):
        self.assertEqual(self.payload["edges"], self.fixture["edges"])
        self.assertEqual(len(self.points), 77)
        with localcontext() as ctx:
            ctx.prec = 55
            cosine, sine = trig_degrees("110.630")
            for axis, value in (("cos", cosine), ("sin", sine)):
                lo, hi = map(F, self.report[f"central_{axis}_beta"])
                self.assertLess(lo, F(value))
                self.assertLess(F(value), hi)
                self.assertLessEqual(hi - lo, F(1, 10**15))
            for raw, q in zip(self.fixture["xyz"], self.points, strict=True):
                u, v, w = (D(x) / 10**7 for x in raw)
                expected = (
                    D("20.8353") * u + D("15.2043") * w * cosine,
                    D("9.93970") * v,
                    D("15.2043") * w * sine,
                )
                for target, sampled in zip(expected, q, strict=True):
                    self.assertLess(abs(F(target) - sampled), F(1, 10**12))

    def test_graph_and_all_local_hands(self):
        inferred = {
            (i, j)
            for i, j in combinations(range(77), 2)
            if sum(
                (x - y) ** 2
                for x, y in zip(self.points[i], self.points[j], strict=True)
            )
            < 4
        }
        self.assertEqual(inferred, {tuple(sorted(e)) for e in self.fixture["edges"]})
        self.assertEqual(self.report["independent_cycles"], 8)
        self.assertEqual(self.report["nonbonded_pairs"], 2842)
        adj = [set() for _ in self.points]
        for i, j in inferred:
            adj[i].add(j)
            adj[j].add(i)
        for xyz in (self.fixture["xyz"], self.points):
            hands = {
                str(i): orientation(xyz, i, row)
                for i, row in enumerate(adj)
                if len(row) == 3
            }
            self.assertEqual(hands, self.report["hands"])
            self.assertEqual(Counter(hands.values()), {1: 23, -1: 12})
        output = star.audit(self.payload)
        self.assertEqual(output["status"], "verified")
        self.assertEqual(
            Counter(len(row["pins"]) for row in output["rows"]), {1: 32, 2: 26}
        )

    def test_sensitivity(self):
        expected = {
            "bond_lower_microangstrom": 1387265,
            "bond_upper_microangstrom": 1547791,
            "nonbond_lower_microangstrom": 2307819,
            "nonincident_segment_gap_lower_microangstrom": 852453,
            "bend_count": 126,
            "max_dot_upper_millionths_angstrom2": -537702,
            "min_abs_det_lower_millionths_angstrom3": 2229439,
            "extra_radius_preserving_hands_cutoff_and_separation_angstrom": "113/1000",
            "extra_radius_preserving_all_bends_angstrom": "27/250",
        }
        self.assertEqual(self.report["one_su_box_and_witness"], expected)
        self.assertEqual(
            cell.measurement("9.93970(10)", True),
            cell.Interval(F("9.9396"), F("9.9398")),
        )
        self.assertEqual(
            cell.measurement("-0.12954(12)", True),
            cell.Interval(F("-0.12966"), F("-0.12942")),
        )
        cos_box, sin_box = cell.cell_trig(cell.measurement("110.630(2)", True))
        with localcontext() as ctx:
            ctx.prec = 55
            for beta in ("110.628", "110.630", "110.632"):
                for reading, box in zip(
                    trig_degrees(beta), (cos_box, sin_box), strict=True
                ):
                    self.assertLessEqual(box.lo, F(reading))
                    self.assertLessEqual(F(reading), box.hi)

    def test_first_acute_bend(self):
        result = self.report["first_right_angle_central_and_witness"]
        self.assertEqual(F(result["strict_lower_angstrom"]), F("0.1127091112"))
        radius = F(result["strict_upper_angstrom"])
        self.assertEqual(radius, F("0.1127091113"))
        p = self.points.copy()
        for i, row in result["acute_displacements_angstrom"].items():
            error = list(map(F, row))
            self.assertLessEqual(sum(x * x for x in error), radius**2)
            p[int(i)] = [x + y for x, y in zip(p[int(i)], error, strict=True)]
        adj = [set() for _ in p]
        for i, j in combinations(range(len(p)), 2):
            if sum((x - y) ** 2 for x, y in zip(p[i], p[j], strict=True)) < 4:
                adj[i].add(j)
                adj[j].add(i)
        self.assertEqual(
            {(i, j) for i, r in enumerate(adj) for j in r if i < j},
            {tuple(sorted(e)) for e in self.fixture["edges"]},
        )
        acute = []
        for i, r in enumerate(adj):
            if len(r) == 3:
                self.assertEqual(orientation(p, i, r), self.report["hands"][str(i)])
            for j, k in combinations(sorted(r), 2):
                d = sum(
                    (x - y) * (z - y) for x, y, z in zip(p[j], p[i], p[k], strict=True)
                )
                self.assertNotEqual(d, 0)
                if d > 0:
                    acute.append([i, j, k])
        self.assertEqual(acute, [[26, 23, 31]])
        changed = {
            "sites": [list(map(str, v)) for v in p],
            "edges": self.payload["edges"],
        }
        self.assertEqual(star.audit(changed)["status"], "verified")

    def test_boundary_drawings(self):
        """Construct both full-rank loss and a different, mixed-sign dependence."""
        margins = self.report["margins_central_and_witness"]

        def dot(a, b):
            return sum(x * y for x, y in zip(a, b, strict=True))

        def add(a, b, t=1):
            return [x + t * y for x, y in zip(a, b, strict=True)]

        def replay(left, right, delta):
            p = self.points.copy()
            for i in left:
                p[i] = add(p[i], delta)
            for j in right:
                p[j] = add(p[j], delta, -1)
            data = {
                "sites": [list(map(str, x)) for x in p],
                "edges": self.payload["edges"],
            }
            return p, star.audit(data)

        cutoff = margins["cutoff_failure_infimum"]
        self.assertEqual(cutoff["indices"], [17, 25])
        v = add(self.points[17], self.points[25], -1)
        self.assertLess((2 + 2 * F(cutoff["strict_lower_angstrom"])) ** 2, dot(v, v))
        self.assertGreater((2 + 2 * F(cutoff["strict_upper_angstrom"])) ** 2, dot(v, v))

        # Project C26 to its opposite face and split the displacement in two.
        rank = margins["star_rank_loss_minimum"]
        self.assertEqual(rank["indices"], [68, 63, 71, 72])
        a, b, c, d = (self.points[j] for j in rank["indices"])
        x, y = add(c, b, -1), add(d, b, -1)
        n = [x[i - 2] * y[i - 1] - x[i - 1] * y[i - 2] for i in range(3)]
        delta = [v * dot(n, add(b, a, -1)) / (2 * dot(n, n)) for v in n]
        self.assertLess(F(rank["strict_lower_angstrom"]) ** 2, dot(delta, delta))
        self.assertLess(dot(delta, delta), F(rank["strict_upper_angstrom"]) ** 2)
        p, out = replay([68], [63, 71, 72], delta)
        self.assertEqual(orientation(p, 68, [63, 71, 72]), 0)
        self.assertEqual(out["status"], "verified")

        # At the second limit C1 lies exactly on the O4--O8 segment.
        order = margins["irregular_height_order_infimum"]
        self.assertEqual(order["indices"], [0, 1, 2])
        a, b, c, d = self.points[:4]
        v = add(c, b, -1)
        q = add(b, v, dot(v, add(a, b, -1)) / dot(v, v))
        for weight in (F(0), F(1, 10**11)):
            r = add(a, add(d, a, -1), weight)
            delta = [t / 2 for t in add(q, r, -1)]
            self.assertLess(F(order["strict_lower_angstrom"]) ** 2, dot(delta, delta))
            self.assertLess(dot(delta, delta), F(order["strict_upper_angstrom"]) ** 2)
            p, out = replay([0, 3], [1, 2], delta)
            self.assertEqual(orientation(p, 0, [1, 2, 3]), 0)
            if weight:
                self.assertEqual(out["status"], "local_obstruction")
                self.assertEqual(out["star"]["site"], 0)
            else:
                self.assertEqual(out["status"], "verified")

    def test_negative_controls(self):
        damaged = Mock()
        damaged.read_bytes.return_value = cell.CIF.read_bytes().replace(
            b"110.630(2)", b"90"
        )
        with self.assertRaisesRegex(ValueError, "digest"):
            cell.witness(damaged)
        fields, sites, names, edges = cell.host(cell.CIF)
        fields["_cell_angle_beta"] = "90"
        wrong = cell.cartesian(fields, sites, names, False)
        with self.assertRaisesRegex(ValueError, "bond disagrees"):
            cell.certify(wrong, edges, True)
        with self.assertRaisesRegex(ValueError, "too wide"):
            cell.rounded(cell.cartesian(fields, sites, names, True))


if __name__ == "__main__":
    unittest.main()
