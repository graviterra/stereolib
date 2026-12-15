"""Recover proper lift classes under coordinate noise and arbitrary shuffling."""

import sys
import unittest
from functools import cache
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_pose_audit as a

r = a.r


@cache
def floor_tick(x: r.F) -> int:
    """Exact signed coordinate floor with a 64 angstrom bracket."""
    s = r.scale(a.TICKS, x)
    low, high = -64 * a.TICKS, 64 * a.TICKS
    while high - low > 1:
        mid = (high + low) // 2
        if r.sign(r.sub(s, r.constant(mid * r.DEN))) >= 0:
            low = mid
        else:
            high = mid
    if abs(low) >= 64 * a.TICKS - 1:
        raise ArithmeticError("bad coordinate bracket")
    return low


def noisy(word: int, mirror: bool, compress: bool) -> list[list[int]]:
    rng = Random(word + int(compress))
    points = []
    for p in r.ideal(word):
        x, y, z = map(floor_tick, p)
        # Shrink all out-of-plane heights, or apply independent extreme
        # axial errors. Rounding costs at most sqrt(3) ticks.
        v = [x, y, z]
        axis = 2 if compress else rng.randrange(3)
        direction = (-1 if z > 0 else 1) if compress else rng.choice((-1, 1))
        v[axis] += direction * (a.ERROR - 2)
        x, y, z = v
        # A proper quarter-turn, optional reflection and a translation
        # deliberately too large for reliable floating-point subtraction.
        points.append([y + 2**90, -x - 2**85, (-z if mirror else z) + 2**80])
    rng.shuffle(points)
    return points


class PoseRecovery(unittest.TestCase):
    def test_exact_geometry(self):
        out = a.audit()
        self.assertEqual(out["proper_classes"], 192)
        self.assertEqual(out["barycenter_orientations_checked"], 48)
        self.assertEqual(out["euclidean_error_ticks_per_site"], 193705251076)
        self.assertEqual(
            out["determinant_error_bound_millionths_angstrom_cubed"], 353336919
        )

    def test_handedness_after_adversarial_noise(self):
        self.assertEqual(a.proper(107), a.proper(4095 ^ 107))
        self.assertNotEqual(a.proper(151), a.proper(4095 ^ 151))
        for word in (0, 0x555, 107, 151, 83, 313):
            for mirror in (False, True):
                for compress in (False, True):
                    with self.subTest(word=word, mirror=mirror, compress=compress):
                        p = noisy(word, mirror, compress)
                        self.assertEqual(
                            a.decode(p), a.proper(word ^ (4095 if mirror else 0))
                        )

    def test_arbitrary_cycle_registration(self):
        p = [[floor_tick(x) for x in row] for row in r.ideal(151)]
        sums = [a.block_sum(p, a.u.block(i)) for i in range(72)]
        for start in range(72):
            for direction in (1, -1):
                ordered = [sums[(start + direction * i) % 72] for i in range(72)]
                residue = direction * (5 - start) % 6
                self.assertEqual(
                    a.proper(a.read_lifts(ordered, residue)), a.proper(151)
                )

    def test_malformed(self):
        with self.assertRaisesRegex(ValueError, "216"):
            a.decode([])
        with self.assertRaisesRegex(ValueError, "integer"):
            a.decode([[0, 0, True]] * 216)
        with self.assertRaisesRegex(ValueError, "integer"):
            a.decode([[0, 0]] * 216)
        with self.assertRaisesRegex(ValueError, "partition"):
            a.decode([[0, 0, 0]] * 216)


if __name__ == "__main__":
    unittest.main()
