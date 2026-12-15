"""Exact checks of the compressed polynomial row and its sample schedule."""

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_polynomial_audit as audit


class PolynomialAudit(unittest.TestCase):
    def test_known_determinant(self):
        # Columns e1,e2,e3 give W(t)=(2-1)(4-1)(4-2)t³.
        x = ((0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1))
        row = audit.compressed(x)
        self.assertEqual(len(row), 22)
        self.assertEqual(row[-7:], tuple(6 * t**3 for t in range(7)))
        for k, r in enumerate((1, 3, 5)):
            self.assertEqual(
                row[5 * k : 5 * k + 5],
                tuple(1 + 2**r * t**2 + 4**r * t**4 for t in range(5)),
            )

    def test_omitted_channels(self):
        for r in (1, 3, 5):
            x, y = audit.collision(r)
            for j in (1, 3, 5):
                self.assertEqual(audit.kernel(x, j) == audit.kernel(y, j), j != r)

    def test_grid_counts_duplicates_and_zero_row(self):
        for p in range(5):
            for d in (0, 1, 4, 9):
                probes = list(audit.triangle([(1,) * d] * p))
                schedule = {
                    (s, t) for s in range(p) for t in range((p - s) * max(d - 1, 0) + 1)
                }
                self.assertEqual({(s, t) for s, t, _ in probes}, schedule)
                self.assertEqual(len(probes), len(schedule))
                for s, t, value in probes:
                    self.assertEqual(value, (s - sum(t**j for j in range(d))) ** p)

    def test_examples_and_seeded_cases(self):
        result = audit.examples()
        self.assertTrue(result["controls"]["labelled"]["chiral"])
        self.assertFalse(result["controls"]["one_swap"]["chiral"])
        self.assertFalse(result["controls"]["planar"]["chiral"])
        self.assertEqual(result["controls"]["regular"]["automorphisms"], 24)
        self.assertFalse(result["controls"]["regular"]["chiral"])
        self.assertGreater(result["random_pairs"], 0)

    def test_cli_and_directed_marking(self):
        request = {
            "xyz": [[0, 0, 0], [1, 0, 0], [0, 1, 0], [0, 0, 1]],
            "kind": [0, 1, 1, 1],
            "bond": [[0, 1, 1, 1], [0, 0, 1, 0], [0, 0, 0, 1], [0, 1, 0, 0]],
            "other": [[0, 0, 0], [0, 1, 0], [1, 0, 0], [0, 0, 1]],
        }
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "frame.json"
            path.write_text(json.dumps(request))
            cmd = [
                sys.executable,
                "-B",
                str(ROOT / "tools" / "ring_polynomial_audit.py"),
                str(path),
            ]
            result = json.loads(subprocess.check_output(cmd))
        self.assertEqual(result["automorphisms"], 3)
        self.assertTrue(result["chiral"])
        self.assertFalse(result["other_matches"])

    def test_validation(self):
        bad = [
            {},
            {"xyz": [[0, 0, True]]},
            {"xyz": [[2.0, 0, 0]]},
            {"xyz": [], "junk": []},
            {"xyz": [], "kind": [1]},
            {"xyz": [], "bond": [[]]},
            {"xyz": [], "other": [[1, 2, 3]]},
        ]
        for data in bad:
            with self.assertRaises(ValueError):
                audit.analyze(data)


if __name__ == "__main__":
    unittest.main()
