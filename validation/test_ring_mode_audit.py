"""Check cyclic Gram diagnostics independently by Fourier and direct geometry."""

import json
import math
import subprocess
import sys
import unittest
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_mode_audit as mode


def values(*x: int) -> mode.Profile:
    return tuple(F(z) for z in x)


class RingModes(unittest.TestCase):
    def test_fourier_check(self):
        # Exhaust small integer profiles. Their nonconstant cosine
        # coefficients must all be nonpositive. Include singular cases.
        for n in range(3, 10):
            for half in product(range(4), repeat=n // 2):
                v = values(0, *half, *reversed(half[: (n - 1) // 2]))
                powers = [
                    -sum(
                        float(x) * math.cos(math.tau * i * k / n)
                        for i, x in enumerate(v)
                    )
                    / 2
                    for k in range(1, n)
                ]
                rank = None if min(powers) < -1e-8 else sum(x > 1e-8 for x in powers)
                self.assertEqual(mode.gram_rank(v), rank, v)
        self.assertIsNone(mode.gram_rank(values(0, 1, -2, 1)))
        self.assertEqual(mode.gram_rank(values(0, 1, 2, 1)), 2)

    def test_regular_simplices(self):
        for n in range(3, 12):
            # One spike in a scalar word gives every nontrivial lag 2/n,
            # despite the high rank of its averaged centered Gram table.
            v = mode.profile([(F(i == 0),) for i in range(n)])
            self.assertEqual(v, (F(0),) + (F(2, n),) * (n - 1))
            self.assertEqual(mode.gram_rank(v), n - 1)

    def test_segment_gap(self):
        rng = Random(7137)
        for n in range(4, 12):
            p = [values(i, rng.randint(-2, 2), rng.randrange(5)) for i in range(n)]
            v = mode.profile(p)
            # The direct sum of all cyclic shifts has squared distances n*v.
            lifted = [sum((p[(j + i) % n] for j in range(n)), ()) for i in range(n)]
            for d in range(2, n - 1):
                m, u = mode.lag_gap(v, d)
                self.assertEqual(
                    n * m,
                    mode.segment_gap(lifted[0], lifted[1], lifted[d], lifted[d + 1]),
                )
                a, b, c = v[d + 1], v[d - 1], v[d] - v[1]
                self.assertEqual(m, a * (1 - u) ** 2 + b * u**2 + 2 * c * u * (1 - u))
                self.assertEqual(m == 0, c < 0 and c * c == a * b)

    def test_exact_crossing(self):
        self.assertEqual(
            mode.classify(values(0, 1, 0, 1))["class"], "repeated_vertices"
        )
        for half in range(3, 14):
            # Sum a period-half simplex and an independent alternating bit.
            v = values(*(int(i % half != 0) + i % 2 for i in range(2 * half)))
            row = mode.classify(v)
            if half % 2:
                self.assertEqual(row["class"], "forced_crossing")
                self.assertEqual(row["edge_offset"], half)
                self.assertEqual(row["parameters"], ["1/2", "1/2"])
                # Any positive simplex admixture breaks the crossing.
                opened = tuple(
                    x + (F(1, 10**40) if i else F(0)) for i, x in enumerate(v)
                )
                self.assertEqual(mode.classify(opened)["class"], "no_forced_crossing")
            else:
                self.assertEqual(row["class"], "repeated_vertices")

    def test_diamond(self):
        out = mode.diamond()
        self.assertEqual(
            out["profile"]["lags"][:7], ["0", "3", "8", "41/3", "20", "73/3", "76/3"]
        )
        a, b = out["poses"]
        self.assertEqual(a["lag_four_histogram"][32], 2)
        self.assertEqual(b["lag_four_histogram"][32], 1)
        self.assertTrue(
            all(F(r["minimum_nonincident_gap_squared"]) > 0 for r in [a, b])
        )

    def test_exact_cayley(self):
        p = [values(i, i**2, i**3) for i in range(6)]
        for t in (F(1, 200), F(2, 3), F(20)):
            q = mode.cayley(p, t)
            self.assertEqual(mode.profile(p), mode.profile(q))
            self.assertEqual(mode.cayley(q, -t), p)
        self.assertTrue(mode.rotate_control(p)["changed_bond_multiset"])

    def test_cli_and_bad_input(self):
        cmd = [
            sys.executable,
            "-B",
            str(ROOT / "tools" / "ring_mode_audit.py"),
            "--lags",
        ]
        out = json.loads(subprocess.check_output([*cmd, "0", "1", "2", "1"]))
        self.assertEqual(out["profiles"][0]["circulant_rank"], 2)
        for values_ in (
            ["0", "1"],
            ["0", "1", "2"],
            ["0", "1/0", "1"],
            ["1", "1", "1"],
        ):
            p = subprocess.run(
                [*cmd, *values_], check=False, capture_output=True, text=True
            )
            self.assertEqual(p.returncode, 2)
            self.assertNotIn("Traceback", p.stderr)

    def test_controls_require_examples(self):
        for fields in ({}, {"MMFF": {}}, {"MMFF": {"1": {}}, "UFF": {}}):
            with self.assertRaisesRegex(ValueError, "nonempty"):
                mode.controls({"cyclohexane": {"fields": fields}})


if __name__ == "__main__":
    unittest.main()
