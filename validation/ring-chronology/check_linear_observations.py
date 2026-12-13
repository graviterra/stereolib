"""Compare linear selection with exhaustive state and measurement enumeration."""

import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from clique_tree_distances import experiment, general_panel, panel
from linear_observations import solve
from stereo_all_views import cross, dot, sub


def read(bundle, x):
    return tuple((x & row).bit_count() % 2 for row in bundle)


def verify(data):
    n = data["dimension"]
    answers = solve(data)
    choices = data["sensors"]
    invisible = {v for v in range(1 << n) if not any(read(data["known"], v))}
    target = data["target"]
    missing = {v for v in invisible if any(read(target, v))}
    hit = [{v for v in invisible if any(read(bundle, v))} for bundle in choices]

    def eliminated(used):
        return set().union(*(hit[i] for i in used))

    optimum = next(
        (
            c
            for c in range(len(choices) + 1)
            if any(
                missing <= eliminated(s) for s in combinations(range(len(choices)), c)
            )
        ),
        None,
    )
    if optimum is None:
        assert not answers["feasible"]
        assert answers["invisible_difference"] in missing - eliminated(
            range(len(choices))
        )
        return
    assert len(invisible) == 1 << (n - answers["known_rank"])
    assert len(invisible - missing) == len(invisible) >> answers["unknown_target_bits"]
    removed = eliminated(answers["selected"])
    assert answers["minimum"] == optimum and missing <= removed
    assert len(invisible - removed) == 1 << answers["remaining_state_bits"]


def mixed():
    # First two triangles are equal, with a four-point overlap between them.
    # The next triangle shares an edge with the first, then a third branches.
    return {
        "pieces": [
            [0, 1, 2, 3],
            [0, 1, 2, 4],
            [0, 1, 2, 4, 5],
            [0, 1, 2, 6],
            [0, 1, 6, 7],
            [1, 2, 6, 8],
        ],
        "links": [[0, 1], [1, 2], [2, 3], [3, 4], [3, 5]],
    }


def exact(data):
    bags = data["pieces"]
    rng = Random(221)
    xyz = [tuple(rng.randrange(-50, 51) for _ in range(3)) for _ in range(9)]
    problem, labels = experiment(data)
    assert problem["dimension"] == 4
    assert panel(data)["minimum"] == 2
    measures = [{} for _ in labels]
    for w in range(16):
        q = list(xyz)
        for j, (ids, shore) in enumerate(
            [
                ((0, 1, 2), (4, 5, 6, 7, 8)),
                ((0, 1, 2), (6, 7, 8)),
                ((0, 1, 6), (7,)),
                ((1, 2, 6), (8,)),
            ]
        ):
            if not w >> j & 1:
                continue
            a, b, c = (q[i] for i in ids)
            axis = cross(sub(b, a), sub(c, a))
            for i in shore:
                h = Fraction(2 * dot(sub(q[i], a), axis), dot(axis, axis))
                q[i] = tuple(x - h * y for x, y in zip(q[i], axis, strict=True))
        for bag in bags:
            for u, v in combinations(bag, 2):
                assert dot(sub(q[u], q[v]), sub(q[u], q[v])) == dot(
                    sub(xyz[u], xyz[v]), sub(xyz[u], xyz[v])
                )
        for (i, j), bundle, mapping in zip(
            labels, problem["sensors"], measures, strict=True
        ):
            value = dot(sub(q[i], q[j]), sub(q[i], q[j]))
            assert mapping.setdefault(read(bundle, w), value) == value
    for mapping in measures:
        assert len(set(mapping.values())) == len(mapping)
    assert panel(dict(data, products=[[0, 3]], known=[[3, 6]]))["minimum"] == 0
    assert panel(dict(data, products=[[0, 1]], known=[[3, 6]]))["minimum"] == 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", type=Path)
    args = parser.parse_args()
    rng = Random(3002)
    for _ in range(1200):
        n = rng.randrange(7)

        def bundle(n=n):
            return [rng.randrange(1 << n) for _ in range(rng.randrange(4))]

        data = {
            "dimension": n,
            "known": bundle(),
            "sensors": [bundle() for _ in range(rng.randrange(9))],
            "target": bundle(),
        }
        verify(data)
    for d in range(1, 6):
        for n in range(2, 10):
            pieces = [list(range(d)) + [d + i] for i in range(n)]
            inputs = {
                "dimension": d,
                "pieces": pieces,
                "links": [[0, i] for i in range(1, n)],
            }
            assert panel(inputs)["minimum"] == n - 1
            assert panel(dict(inputs, products=[[0, n - 1]]))["minimum"] == 1
    sample = mixed()
    exact(sample)
    for _ in range(60):
        inp = dict(
            sample,
            products=[[rng.randrange(6) for _ in range(4)] for _ in range(2)],
            known=[rng.sample(range(9), 2)],
        )
        problem, _ = experiment(inp)
        verify(problem)
    if args.example:
        with args.example.open("x") as f:
            f.write(json.dumps(sample, indent=2) + "\n")
    print(
        json.dumps(
            {
                "binary": 1200,
                "mixed": 60,
                "shared": 40,
                "sample": general_panel(sample),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    main()
