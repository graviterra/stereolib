"""Adversarial tests for permutation recovery at the integer noise limit."""

import sys
import unittest
from functools import cache
from itertools import combinations
from pathlib import Path
from random import Random

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_unlabelled_audit as u

r = u.r


@cache
def floor_length(x: r.F) -> int:
    """Compute floor ticks directly by comparing squared quantities."""
    lo, hi = 0, 100 * u.TICKS
    s = r.scale(u.TICKS**2, x)
    while hi - lo > 1:
        m = (lo + hi) // 2
        if r.sign(r.sub(s, r.constant((m * r.DEN) ** 2))) >= 0:
            lo = m
        else:
            hi = m
    return lo


def shuffled(word: int, noise: int) -> u.Matrix:
    rng = Random(378 + word)
    pose = r.ideal(word)
    rng.shuffle(pose)
    d = [[0] * len(pose) for _ in pose]
    for i, j in combinations(u.ATOMS, 2):
        x = floor_length(r.squared(pose[i], pose[j]))
        # Both choices are within the budget even if the ideal length
        # has a nonzero fractional part in ticks.
        direction = noise or rng.choice((-1, 1))
        delta = u.ERROR if direction > 0 else 1 - u.ERROR
        d[i][j] = d[j][i] = x + delta
    return d


class UnlabelledRing(unittest.TestCase):
    def test_exact_bounds(self):
        out = u.audit()
        self.assertEqual(out["distinct_class_distance_floor_ticks"], 774821004306)
        self.assertEqual(
            out["classes_under_all_atom_permutations_and_reflections"], 122
        )

    def test_permuted_noisy_ideal_atoms(self):
        # All optional C-C and H-H edges present, all absent, or mixed.
        for word, noise in [(0, -1), (0x555, 1), (0x053, 0), (0x08B, 0)]:
            with self.subTest(word=word):
                self.assertEqual(u.decode(shuffled(word, noise)), u.canonical(word))
        self.assertNotEqual(u.canonical(0x053), u.canonical(0x08B))

    def test_all_words_at_transition_boundary(self):
        representatives = set()
        for word in range(4096):
            obs = []
            for i in range(72):
                # The six-step pair starts in the cell containing i.
                j = (i - 3) // 6 % 12
                bit = ((word >> j) ^ (word >> ((j + 1) % 12))) & 1
                # Force the two transition classes as close together as
                # integer observations permit: one tick apart.
                delta = 1 - u.ERROR if bit else u.ERROR
                obs.append(u.MAXIMA[i % 6][bit] + delta)
            offset = word % 72
            obs = obs[offset:] + obs[:offset]
            if (word >> 7) & 1:
                obs.reverse()
            answer = u.read_roles(obs)
            self.assertEqual(answer, u.canonical(word))
            representatives.add(answer)
        self.assertEqual(len(representatives), 122)

    def test_reject_invalid_tables(self):
        with self.assertRaisesRegex(ValueError, "216 rows"):
            u.decode([])
        d = [[0] * 216 for _ in range(216)]
        with self.assertRaisesRegex(ValueError, "partition"):
            u.decode(d)
        d[0][1] = 1
        with self.assertRaisesRegex(ValueError, "matrix"):
            u.decode(d)
        d[0][1] = d[1][0] = -1
        with self.assertRaisesRegex(ValueError, "nonnegative"):
            u.decode(d)
        with self.assertRaisesRegex(ValueError, "no unique"):
            u.read_roles([0] * 72)
        # A single transition cannot close.
        v = [u.MAXIMA[i % 6][0] for i in range(72)]
        v[5] = u.MAXIMA[5][1]
        with self.assertRaisesRegex(ValueError, "no unique"):
            u.read_roles(v)


if __name__ == "__main__":
    unittest.main()
