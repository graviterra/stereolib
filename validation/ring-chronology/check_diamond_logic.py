"""Replay local and eight-site constraints, plus exact-cover counts. Standard Python."""

import argparse
import json
import sys
from collections import Counter
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import exact_cover
from diamond_fit import embeddings, placements
from diamond_geometry import neighbors, ports, signs
from diamond_logic import allowed, library, methyl_ring, solve

SITES = (0, 3, 4, 7, 8, 12, 15, 16)


def distance(p, q):
    return sum(abs(a - b) for a, b in zip(p, q, strict=True))


def backbones(n):
    """Independent path enumeration, closing at the first ligand of 0."""
    o = (0,) * 4
    last, first = neighbors(o)[:2]
    path = [o, first]

    def visit():
        i = len(path)
        for p in neighbors(path[-1]):
            remaining = n - i - 1
            if distance(p, last) > remaining or p in path:
                continue
            if any(
                distance(q, p) < min(3, i - j, n - i + j) for j, q in enumerate(path)
            ):
                continue
            path.append(p)
            if not remaining:
                yield tuple(path)
            else:
                yield from visit()
            path.pop()

    yield from visit()


def decorate(cycle, sites):
    """An added leaf must be at distance >=3 except at its parent and their neighbours."""
    n = len(cycle)
    points = list(cycle)

    def visit(k):
        if k == len(sites):
            yield tuple(points)
            return
        i = sites[k]
        for p in neighbors(points[i]):
            if p in points:
                continue
            if any(
                distance(p, q) < 3 and j not in (i, (i - 1) % n, (i + 1) % n)
                for j, q in enumerate(points)
            ):
                continue
            points.append(p)
            yield from visit(k + 1)
            points.pop()

    yield from visit(0)


def patterns(n, sites, folder):
    adj = methyl_ring(n, sites)
    bare = list(backbones(n))
    direct = {pts for cycle in bare for pts in decorate(cycle, sites)}
    model = list(map(tuple, embeddings(placements(adj, mode="unshared"))))
    assert len(direct) == len(model) and direct == set(model)
    assert all(ports(pts) == list(map(sorted, adj)) for pts in model)

    def read(pts):
        w = signs(pts, adj)
        return "".join(w[i] for i in sites)

    counts = Counter(map(read, model))
    missing = sorted(
        set(map("".join, product("01", repeat=len(sites)))) - counts.keys()
    )
    for j in range(len(sites)):
        assert len({w[:j] + w[j + 1 :] for w in counts}) == 1 << (len(sites) - 1)
    sym = sum(
        {(s * i + t) % n for i in sites} == set(sites)
        for s in (1, -1)
        for t in range(n)
    )
    if n == 6:
        assert len(bare) == 2 and len(model) == 18 and missing == ["0000", "1111"]
        assert direct == {p for s, p in library()}
        for w, k in counts.items():
            assert k == 1 + (w[0] != w[2] and w[1] != w[3])
        for a, b, c in product((0, 1), repeat=3):
            assert counts[f"{a}{b}{a}{c}"] == int(not (a == b == c))
    else:
        assert (len(bare), len(model), sym) == (384, 1088, 1)
        assert missing == ["00000110", "11111001"]
    summary = {
        "n": n,
        "sites": sites,
        "backbones": len(bare),
        "placements": len(model),
        "words": len(counts),
        "missing": missing,
        "graph_symmetries": sym,
    }
    (folder / f"ring{n}.json").write_text(
        json.dumps(
            {
                **summary,
                "graph": adj,
                "histogram": dict(sorted(counts.items())),
                "rows": [(read(p), p) for p in sorted(model)],
            }
        )
        + "\n"
    )
    return summary


def examples(inputs, folder):
    result = {}
    for fn in sorted(inputs.glob("*-proof.json")):
        name = fn.stem.removesuffix("-proof")
        data = exact_cover.read_json(inputs / f"{name}.json")
        proof = exact_cover.read_json(fn)
        exact_cover.verify(data, proof)
        target = folder / name
        report = solve(data, target, certify=name != "ladder101")
        assert report["count"] == proof["count"]
        records = exact_cover.read_json(target / "records.json")
        assert records["library"] == json.loads(json.dumps(library()))
        if report["count"]:
            values = {1: 0}
            for g, j in zip(records["gates"], records["witness_rows"], strict=True):
                assigned = dict(allowed(g))[j]
                for u, b in assigned.items():
                    assert values.setdefault(u, b) == b
            assert len(values) == report["variables"]
            assert [i for i in range(len(data["sets"])) if values[i + 2]] == report[
                "cover"
            ]
        result[name] = {k: v for k, v in report.items() if k != "cover"}
    assert result["yes"]["count"] == 1 and result["no"]["count"] == 0
    assert result["ladder101"]["count"] == 927372692193078999176
    return result


def random_checks():
    rng = Random(20390)
    for idx in range(256):
        u = list(range(rng.randrange(7)))
        rows = [
            [x for x in u if rng.randrange(3) == 0] for _ in range(rng.randrange(10))
        ]
        count = sum(
            all(
                sum(x in s for b, s in zip(sel, rows, strict=True) if b) == 1 for x in u
            )
            for sel in product([0, 1], repeat=len(rows))
        )
        data = {"universe": u, "sets": rows}
        assert solve(data, certify=idx < 32)["count"] == count


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("examples", type=Path)
    p.add_argument("--export", type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error("enable assertions")
    with TemporaryDirectory() as tmp:
        folder = args.export or Path(tmp) / "out"
        folder.mkdir(parents=True)
        random_checks()
        out = {
            "random": 256,
            "examples": examples(args.examples, folder),
            "gates": [
                patterns(6, tuple(range(4)), folder),
                patterns(18, SITES, folder),
            ],
        }
        print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
