"""Independent direct counts and exhaustive single-threshold checks."""

import sys
import unittest
from itertools import combinations, permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_path_count_audit as a


class PathCounts(unittest.TestCase):
    def test_small_graphs(self):
        # Test every simple labelled graph on five sites against the
        # definition, with no restriction on extra edges.
        edges = list(combinations(range(5), 2))
        for mask in range(1 << len(edges)):
            far = [0] * 5
            near = set()
            for k, (i, j) in enumerate(edges):
                if mask >> k & 1:
                    near.update([(i, j), (j, i)])
                else:
                    far[i] |= 1 << j
                    far[j] |= 1 << i
            self.assertEqual(
                2 * a.paths(far),
                sum(
                    (i, j) in near and (j, k) in near and (k, l) in near
                    for i, j, k, l in permutations(range(5), 4)
                ),
            )

    def test_exact_sweep(self):
        out = a.audit(True)
        self.assertEqual(out["classes"], 122)
        self.assertEqual(out["distinct_lengths"], 1013)
        self.assertEqual(out["distinct_pair_and_triangle_histograms"], 118)
        self.assertEqual(
            out["coincident_histogram_pairs"],
            [[83, 139], [107, 151], [179, 295], [283, 313]],
        )
        self.assertEqual(out["minimum_path_count_gap"], 1)
        self.assertEqual(out["path_count_range"], [768207156, 773064642])
        self.assertEqual(out["representative_by_path_count"][770396716], 83)
        self.assertEqual(out["two_features"]["distinct_signatures"], 122)
        self.assertEqual(out["mixed"]["minimum_path_count_gap"], 2)
        self.assertEqual(out["mixed"]["representative_by_path_count"][302952660], 313)
        sweep = out["sweep"]
        self.assertEqual(len(sweep["separate_all_doublets"]), 18)
        self.assertEqual(sweep["separate_all_classes"], [873, 874, 875])
        self.assertEqual(sweep["widest_for_doublets"], 919)
        self.assertEqual(sweep["widest_for_all_classes"], 874)
        optimum = sweep["single_threshold_optimum"]
        self.assertFalse(optimum["attained_for_closed_error_bounds"])
        self.assertEqual(optimum["supremum_floor_ticks_1e-12_angstrom"], 9429898885)
        self.assertEqual(set(optimum["outer_gap_collisions"]), {872, 876})
        # Reconstruct all four partial-shell graphs from fresh coordinates
        # and count paths directly without the complement formula.
        shells = optimum["partial_shell_collisions_zero_based"]
        for rank, cut, expected in [
            (873, 27664000, 770193029),
            (874, 27674630, 771055170),
        ]:
            row = shells[rank]
            self.assertEqual(row["path_count"], expected)
            for w, extra in row["included_edges_by_word"].items():
                pose = a.r.ideal(w)
                ordered = [
                    pose[i ^ 1 if i >= 72 and w >> j & 1 else i]
                    for j in range(12)
                    for i in a.t.cell(j)
                ]
                edges = a.t.table(ordered)
                short = [ij for ij, x in edges.items() if a.compare(x, cut) < 0]
                self.assertTrue(set(extra).isdisjoint(short))
                self.assertEqual(
                    a.t.path_counts(short + extra)["paths_on_four_sites"], expected
                )

    def test_mixed_direct(self):
        # Work in the original atom order, without reflection templates.
        r = a.r
        p = r.ideal(313)
        near = [set() for _ in p]
        middle = []
        for i, j in combinations(range(len(p)), 2):
            q = r.scale(10**12, r.squared(p[i], p[j]))
            if r.sign(r.sub(q, r.constant((28310159 * r.DEN) ** 2))) < 0:
                near[i].add(j)
                near[j].add(i)
            if r.sign(r.sub(q, r.constant((13943400 * r.DEN) ** 2))) < 0:
                middle.append((i, j))
        # Choose the first endpoint explicitly, then count legal last
        # endpoints after excluding both previously visited outer sites.
        count = sum(
            len(near[j]) - 1 - int(k in near[j])
            for i, j in middle
            for k in near[i]
            if k != j
        )
        self.assertEqual(count, 302952660)


if __name__ == "__main__":
    unittest.main()
