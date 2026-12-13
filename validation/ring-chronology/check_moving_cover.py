"""Read the moving-site exact-cover examples and test nonuniform sections."""

import argparse
import json
import sys
from itertools import product
from pathlib import Path
from random import Random

from rdkit import rdBase

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from exact_cover import read_json, verify
from exact_cover import solve as independent
from frame_orbit import action, analyze
from moving_cover import probe, solve, splice


def check_words():
    # 8^3 local words modulo independent even flips, then rotation.
    cases = 0
    for hands in product(range(8), repeat=3):
        w = splice((1, 2, 3), 3, hands)
        rec, _ = probe(w)
        equal = len({v.bit_count() % 2 for v in hands}) == 1
        assert rec["fixed_site_rank"] == 6
        assert rec["equivalent_sections"] == equal
        assert rec["minimum_odd"] == 3 and rec["minimum_product_orbits"] == 1
        if all(h <= 1 for h in hands):
            answer = analyze(action(w, stated_tetrahedra=True))
            assert answer["first_odd_moment"] == 3 and answer["minimum_count"] == 3
            assert answer["orientations"] == (64 if equal else 192)
            assert answer["mean"].lstrip("-") == ("1" if equal else "1/3")
        cases += 1
    for copies in [0, 1, 2, 4, 6]:
        try:
            splice((1,), copies)
        except ValueError:
            continue
        raise AssertionError("accepted invalid copy count")
    for rows, k in [((0,), 1), ((1,), None), ((0, 0), 1), ((1, 1), None)]:
        out, _ = probe(splice(rows, 5))
        assert out["minimum_odd"] == k
    return cases


def random_cases():
    rng = Random(1820471)
    for i in range(100):
        u = list(range(rng.randrange(7)))
        sets = [[a for a in u if rng.getrandbits(1)] for _ in range(rng.randrange(7))]
        problem = {"universe": u, "sets": sets}
        answer = solve(problem, 3 if i % 2 else 5)
        check = independent(problem)
        verify(problem, check)
        assert check["count"] == answer["count"]
    return 100


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("examples", type=Path)
    parser.add_argument("--export", type=Path)
    parser.add_argument(
        "--ladder", action="store_true", help="include the 106944-carbon graph"
    )
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with assertions enabled")
    if args.export:
        args.export.mkdir(parents=True)
    reports = {}
    files = sorted(args.examples.glob("*-proof.json"))
    assert len(files) == 10
    for proof in files:
        name = proof.name.removesuffix("-proof.json")
        if name == "ladder101" and not args.ladder:
            continue
        problem = read_json(args.examples / (name + ".json"))
        check = read_json(proof)
        verify(problem, check)
        report = solve(problem, export=args.export / name if args.export else None)
        assert report["count"] == check["count"]
        assert report["squared_distance_at_threshold"] == 12 * check["count"]
        reports[name] = report
    print(
        json.dumps(
            {
                "rdkit": rdBase.rdkitVersion,
                "orientation_cases": check_words(),
                "random_cases": random_cases(),
                "examples": reports,
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
