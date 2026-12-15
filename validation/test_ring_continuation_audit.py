"""Check the finite five-site continuation experiment with exact arithmetic."""

import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_continuation_audit as replay


class ContinuationAudit(unittest.TestCase):
    def test_windows(self):
        for n, width in [(1, "1/2"), (8, "1/100"), (5, "1e-100"), (11, "999/1000")]:
            with self.subTest(n=n, width=width):
                epsilon = Fraction(width)
                result = replay.audit(n, epsilon)
                self.assertEqual(
                    result["strict_and_closed"],
                    ["0" * i + "1" * (n - i) for i in range(n)],
                )
                us = [Fraction(value) for value in result["u"]]
                vs = [Fraction(value) for value in result["v"]]
                self.assertEqual(us, [epsilon * i / (32 * n) for i in range(n)])
                self.assertEqual(len(set(vs)), n)
                for i, u in enumerate(us):
                    for j, v in enumerate(vs):
                        self.assertTrue(-1 < v < 0)
                        # Recompute the arm dot product by the cosine half-angle identity.
                        x, y = (2 / (1 + t * t) - 1 for t in (u, v))
                        wz = u * v * (1 + x) * (1 + y)
                        k = 4 - 2 * (x + y + wz)
                        self.assertGreater(k, 1)
                        self.assertEqual(k < 1 + epsilon, i <= j)
                        self.assertNotEqual(k, 1 + epsilon)

    def test_cli(self):
        command = [sys.executable, "-B", str(ROOT / "tools/ring_continuation_audit.py")]
        output = subprocess.check_output(command + ["--size", "3", "--epsilon", "1/7"])
        self.assertEqual(json.loads(output), replay.audit(3, Fraction(1, 7)))
        for arg in ("0", "1", "-1/4", "1/0"):
            run = subprocess.run(
                command + [f"--epsilon={arg}"], check=False, capture_output=True
            )
            self.assertEqual(run.returncode, 2)
            self.assertNotIn(b"Traceback", run.stderr)

    def test_invalid_size(self):
        with self.assertRaises(ValueError):
            replay.audit(0, Fraction(1, 2))


if __name__ == "__main__":
    unittest.main()
