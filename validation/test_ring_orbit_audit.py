"""Independent exhaustive checks of the signed component graph replay."""

import itertools
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ring_orbit_audit as audit


def brute_force(n, edges):
    return any(
        all((hands[i] != hands[j]) == (kind == "mirror") for i, kind, j in edges)
        for hands in itertools.product((-1, 1), repeat=n)
    )


class SignedGraphTests(unittest.TestCase):
    def test_all_small_graphs(self):
        total = feasible = 0
        for n in range(4):
            possible = [
                (i, kind, j)
                for i, j in itertools.combinations_with_replacement(range(n), 2)
                for kind in ("direct", "mirror")
            ]
            for mask in range(1 << len(possible)):
                edges = [x for k, x in enumerate(possible) if mask >> k & 1]
                data: audit.Report = {"n": n, "direct": [], "mirror": []}
                for i, kind, j in edges:
                    data[kind].append([i, j])
                graph = audit.parse(data)
                report = audit.solve(graph)
                self.assertEqual("hands" in report, brute_force(n, edges), data)
                audit.verify(graph, report)
                total += 1
                feasible += "hands" in report
        self.assertEqual((total, feasible), (4165, 199))

    def test_pentagon_components(self):
        cases = audit.pentagons()
        self.assertEqual(set(cases), {"labelled", "paired", "cut"})
        labelled, paired, cut = (cases[k] for k in ("labelled", "paired", "cut"))
        self.assertEqual(labelled["graph"]["mirror"], [[0, 0]])
        self.assertEqual(labelled["certificate"], {"walk": [[0, "mirror", 0]]})
        self.assertEqual(paired["graph"]["mirror"], [[0, 1]])
        self.assertEqual(paired["certificate"], {"hands": [1, -1]})
        self.assertIn([0, 1], cut["graph"]["direct"])
        self.assertEqual(cut["graph"]["mirror"], [[0, 1]])
        self.assertEqual(len(cut["certificate"]["walk"]), 2)
        for case in cases.values():
            audit.verify(audit.parse(case["graph"]), case["certificate"])

    def test_disconnected_reversed_and_duplicated_edges(self):
        graph = audit.parse(
            {"n": 7, "direct": [[3, 4], [3, 4], [4, 5]], "mirror": [[5, 3]]}
        )
        report = audit.solve(graph)
        self.assertEqual(len(report["walk"]), 3)
        audit.verify(graph, report)
        audit.verify(
            graph, {"walk": [[5, "direct", 4], [4, "direct", 3], [3, "mirror", 5]]}
        )

    def test_reject_malformed_input(self):
        for data in (
            {},
            {"n": 2, "direct": []},
            {"n": -1, "mirror": [], "direct": []},
            {"n": True, "direct": [], "mirror": []},
            {"n": 1, "direct": [], "mirror": [[True, 0]]},
            {"n": 1, "direct": [], "mirror": [0, 0]},
            {"n": 1, "direct": [[-1, 0]], "mirror": []},
            {"n": 1, "direct": [[0, 1]], "mirror": []},
            {"n": 1, "direct": [], "mirror": [], "mirrors": [[0, 0]]},
        ):
            with self.assertRaises(ValueError, msg=repr(data)):
                audit.parse(data)

    def test_reject_false_reports(self):
        graph = audit.parse({"n": 2, "direct": [[0, 1]], "mirror": [[0, 1]]})
        for report in (
            {"hands": [1, 1]},
            {"hands": [-1, 1]},
            {"hands": []},
            {"walk": []},
            {"walk": [[0, "mirror", 1]]},
            {"walk": [[0, "direct", 1], [1, "direct", 0]]},
            {"walk": [[0, "mirror", 0]]},
            {"walk": [[0, "direct", 1], [0, "mirror", 1]]},
            {"walk": [[0, "direct", 1], [True, "mirror", 0]]},
            {"walk": [[0, "direct", 1], [1, "mirror", 0]], "hands": [1, -1]},
        ):
            with self.assertRaises(ValueError, msg=repr(report)):
                audit.verify(graph, report)
        singleton = audit.parse({"n": 1, "direct": [], "mirror": []})
        for hand in (True, 1.0, 0, "1"):
            with self.assertRaises(ValueError):
                audit.verify(singleton, {"hands": [hand]})

    def test_cli_replay(self):
        cmd = [sys.executable, "-B", str(ROOT / "tools" / "ring_orbit_audit.py")]
        with tempfile.TemporaryDirectory() as d:
            source = Path(d) / "graph.json"
            report = Path(d) / "certificate.json"
            source.write_text(json.dumps({"n": 1, "direct": [], "mirror": [[0, 0]]}))
            output = subprocess.check_output([*cmd, str(source)])
            report.write_bytes(output)
            replay = [*cmd, str(source), "--verify", str(report)]
            self.assertEqual(
                json.loads(subprocess.check_output(replay)), {"verified": True}
            )
            report.write_text('{"hands": [1]}')
            self.assertNotEqual(
                subprocess.run(replay, check=False, capture_output=True).returncode, 0
            )
            source.write_text(
                '{"n": 1, "direct": [], "mirror": [[0, 0]], "mirror": []}'
            )
            self.assertNotEqual(
                subprocess.run(replay, check=False, capture_output=True).returncode, 0
            )


if __name__ == "__main__":
    unittest.main()
