"""Replay the flexible-ring certificates and check indexed cover counts."""

import argparse
import json
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import corridor_cip as cip
import exact_cover
import flexible_cover
import flexible_eighteen as ring
import flexible_junction
import flexible_pair
import flexible_six
import flexible_twosite
from diamond_logic import methyl_ring
from flexible_six import require


def cover_checks(folder, export):
    result = {}
    for item in sorted(folder.glob("*-proof.json")):
        name = item.name.removesuffix("-proof.json")
        path = export / f"{name}.json"
        problem = exact_cover.read_json(folder / f"{name}.json")
        answer = flexible_cover.solve(problem, path)
        proof = exact_cover.read_json(item)
        exact_cover.verify(problem, proof)
        require(answer["count"] == proof["count"], "independent exact-cover count")
        result[name] = answer
        data = json.loads(path.read_text())
        require(data["fixed_bits"] == {"1": 0}, "missing reference constraint")
        if answer["variables"] <= 15:
            total = 0
            for sample in product(range(2), repeat=answer["variables"]):
                if any(sample[int(i) - 1] != b for i, b in data["fixed_bits"].items()):
                    continue
                total += all(
                    "".join(str(sample[abs(i) - 1] ^ (i < 0)) for i in row)
                    in data["admissible"]
                    for row in data["four_sites"]
                )
            require(total == proof["count"], "exported constraints count")
        bits = data["bits"]
        if answer["count"]:
            require(bits[0] == 0, "unfixed mirror")
            for lits, word in zip(
                data["four_sites"], data["witness_words"], strict=True
            ):
                w = "".join(str(bits[abs(i) - 1] ^ (i < 0)) for i in lits)
                require(
                    w == word and word in data["admissible"], "inconsistent witness"
                )
            cover = [i for i in range(len(problem["sets"])) if bits[i + 1]]
            require(answer["cover"] == cover, "cover and bits differ")
            exact_cover.verify(problem, {"cover": cover})
        else:
            require(
                bits is None and data["witness_words"] is None, "unexpected witness"
            )
    require(len(result) == 10, "expected ten examples")
    return result


def random_covers():
    rng = Random(101)
    for _ in range(256):
        items = list(range(rng.randrange(7)))
        sets = [
            [x for x in items if rng.randrange(2)] for _ in range(rng.randrange(10))
        ]
        problem = {"universe": items, "sets": sets}
        count = sum(
            sorted(x for a, take in zip(sets, mask, strict=True) if take for x in a)
            == items
            for mask in product(range(2), repeat=len(sets))
        )
        require(
            count == flexible_cover.solve(problem)["count"],
            "brute force count mismatch",
        )
    return 256


def reject(fun, *args):
    try:
        fun(*args)
    except (ValueError, ArithmeticError):
        return
    raise ArithmeticError("negative control accepted")


def rank_checks():
    graph = [[j for j in range(4) if i != j] for i in range(4)]
    reject(cip.priority, graph)
    reject(cip.plan, graph, 3, {0: [1, 2, 3], 1: [2, 0, 3], 2: [0, 1, 3], 3: [0, 1, 2]})
    reject(cip.plan, methyl_ring(7, [0]))
    reject(cip.plan, methyl_ring(6, [0, 2]), 1, {0: [6, 1, 5], 2: [3, 1, 7]})
    require(
        cip.priority(methyl_ring(6, [0, 2])) == {0: [1, 5, 6], 2: [1, 3, 7]},
        "distance ordering",
    )
    mixed = [[1, 2, 3], [0, 4, 5, 6], [0], [0], [1], [1], [1]]
    ranks = {0: [1, 3, 2], 1: [0, 5, 6, 4]}
    expanded = cip.extend(mixed, 3, ranks)
    expected = {u: [mixed[u].index(v) for v in row] for u, row in ranks.items()}
    got = {
        u: [expanded[u].index(v) for v in row]
        for u, row in cip.priority(expanded).items()
    }
    require(expected == got, "prescribed priority order")
    tests = 0
    for n in (4, 5):
        core = [[j for j in range(n) if j != i] for i in range(n)]
        edges = list(combinations(range(n), 2))
        for i in range(50):
            Random(500 * n + i).shuffle(edges)
            order = {
                u: sorted(row, key=lambda v: edges.index(tuple(sorted((u, v)))))
                for u, row in enumerate(core)
            }
            planned = cip.extend(core, 2, order)
            ranks = cip.priority(planned)
            for u, neighbors in ranks.items():
                require(
                    [core[u][planned[u].index(v)] for v in neighbors] == order[u],
                    "wrong plan",
                )
            tests += 1
    return tests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "folder", type=Path, help="folder with examples and chemistry/eighteen.json"
    )
    parser.add_argument(
        "--export", type=Path, help="fresh directory for linked witnesses"
    )
    args = parser.parse_args()
    data = json.loads((args.folder / "chemistry/eighteen.json").read_text())
    broken = [row[:] for row in data["shared"]["pm"]]
    broken[3][0] += 10**8
    reject(ring.enclose, broken)
    reject(ring.trial_inverse, [[1, 2], [1, 2]])
    reject(ring.certificate, dict(data, individual={}), False)
    changed = json.loads(json.dumps(data))
    changed["shared"]["tangents"][3][0] += 20_000_000
    reject(ring.certificate, changed, True)
    with TemporaryDirectory() as temp:
        export = args.export or Path(temp) / "linked"
        export.mkdir(parents=True)
        checks = {
            "junction": flexible_junction.certificate(),
            "two_site": flexible_twosite.certificate(),
            "six": flexible_six.certificate(),
            "pair": flexible_pair.certificate(),
            "shared": ring.certificate(data, True)[0],
            "individual": ring.certificate(data, False)[0],
            "orders": rank_checks(),
            "random_covers": random_covers(),
            "counts": cover_checks(args.folder / "examples", export),
        }
        print(json.dumps(checks, sort_keys=True, default=str, indent=2))


if __name__ == "__main__":
    main()
