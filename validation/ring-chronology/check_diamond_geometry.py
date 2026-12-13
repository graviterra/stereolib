"""Standard-library geometric regression and ordinary exact-cover certificates."""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations_with_replacement, pairwise, product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
import diamond_fit as fit
import diamond_geometry as g
from diamond_logic import methyl_ring


def boxes():
    count = 0
    rng = Random(1531)
    for w in combinations_with_replacement(range(5), 4):
        for r in range(-1, sum(w) + 1):
            if max(w) > min(r + 1, sum(w) - r):
                continue
            pts = list(g.box(w, r))
            assert g.bounds(pts)[1:] == (w, r)
            assert g.box_size(w, r) == len(pts)
            rng.shuffle(pts)
            adj = g.ports(pts)
            for ns in adj:
                rng.shuffle(ns)
            reading = g.signs(pts, adj)
            got = g.classify(adj, reading)
            assert got["words"] == [reading]
            assert g.signs(got["coordinates"], adj) == got["coordinate_word"] == reading
            assert got["chiral"] == all(s > 0 for _, s in g.motions(pts))
            assert sorted(got["widths"]) == list(w)
            assert min(got["lower_sum"], sum(w) - 1 - got["lower_sum"]) == min(
                r, sum(w) - 1 - r
            )
            assert min(g.distances(g.vacancies(pts)), default=g.FLOOR) >= g.FLOOR
            if sum(b != "-" for b in reading) > 1:
                i = next(i for i, b in enumerate(reading) if b != "-")
                assert not g.classify(
                    adj, reading[:i] + str(1 - int(reading[i])) + reading[i + 1 :]
                )["consistent"]
            cells = {g.add(p, (-2, 0, 0, 0)) for p in pts}
            thick = g.cages(cells)
            assert g.complete_cells(thick) == cells
            assert g.hull(thick) == thick
            assert g.bounds(thick)[1:] == (tuple(a + 1 for a in w), r + 2)
            assert Counter(s for _, s in g.motions(pts)) == Counter(
                s for _, s in g.motions(sorted(thick))
            )
            count += 1
    return count


def closures():
    """Exhaust rooted connected lattice sets of sizes 1 to 7."""
    z = (0,) * 4
    forms = {frozenset([z])}
    tally = Counter()
    for size in range(1, 8):
        for s in forms:
            pairs = g.vacancies(s)
            d = min(g.distances(pairs), default=g.FLOOR)
            shared = len({q for _, q in pairs}) < len(pairs)
            if shared:
                assert d == g.ONE_GAP
                tally["shared"] += 1
            elif g.hull(s) != s:
                assert d == g.GAUCHE
                tally["bend"] += 1
            else:
                assert d >= g.FLOOR
                tally["box"] += 1
            assert not (g.hull(s) == s and shared)
        if size < 7:
            forms = {
                s | {q} for s in forms for p in s for q in g.neighbors(p) if q not in s
            }
    return dict(sorted(tally.items()))


def cells():
    cases = 0
    for n in range(6):
        for word in product("1234", repeat=n):
            if any(a == b for a, b in pairwise(word)):
                continue
            vs = g.cell_path("".join(word))
            pts = g.cages(vs)
            full = g.hull(vs, -2)
            assert g.hull(pts) == g.cages(full)
            assert g.complete_cells(g.hull(pts)) == full
            cases += 1
    assert (
        g.hull(g.cages(g.cell_path("123")))
        == g.hull(g.cages(g.cell_path("1231")))
        == g.cages(g.cell_path("12312"))
    )
    # A missing cell can be present in the union already.
    whole = {g.add(p, (-2, 0, 0, 0)) for p in g.box((1, 1, 1, 1), 1)}
    assert g.cages(whole - {(-3, 0, 0, 1)}) == g.cages(whole)
    return cases


def independent(adj):
    """Generate normalized placements along a spanning tree, then filter."""
    root = max(range(len(adj)), key=lambda i: len(adj[i]))
    order = [root]
    for i in order:
        order.extend(j for j in adj[i] if j not in order)
    where = {root: (0,) * 4}
    where.update(zip(adj[root][:2], g.neighbors(where[root])))

    def walk():
        if len(where) == len(adj):
            yield [where[i] for i in range(len(adj))]
            return
        i = order[len(where)]
        j = next(k for k in adj[i] if k in where)
        for p in g.neighbors(where[j]):
            if p in where.values():
                continue
            if any((v in adj[i]) != (q in g.neighbors(p)) for v, q in where.items()):
                continue
            where[i] = p
            yield from walk()
            del where[i]

    if len(where) == 3 and adj[root][0] in adj[adj[root][1]]:
        return
    yield from walk()


def cross_check():
    rng = Random(3212)
    num = 0
    for n in range(1, 8):
        for _ in range(12):
            adj = [[] for _ in range(n)]
            for i in range(1, n):
                j = rng.choice([v for v in range(i) if len(adj[v]) < 4])
                adj[i].append(j)
                adj[j].append(i)
            for i in range(n):
                if n > 2 and rng.randrange(5) == 0:
                    j = rng.randrange(n)
                    if i != j and j not in adj[i] and max(len(adj[i]), len(adj[j])) < 4:
                        adj[i].append(j)
                        adj[j].append(i)
                rng.shuffle(adj[i])
            answers = [
                (g.signs(pts, adj), min(g.distances(g.vacancies(pts)), default=g.FLOOR))
                for pts in independent(adj)
            ]
            for mode, cut in zip(fit.MODES, (0, g.GAUCHE, g.FLOOR), strict=True):
                histogram = Counter(w for w, d in answers if d >= cut)
                assert fit.solve(adj, mode=mode)["words"] == histogram
                if mode == "box":
                    assert set(g.classify(adj).get("words", [])) == set(histogram)
                word = "".join(
                    "-" if len(row) < 3 else rng.choice("01?") for row in adj
                )
                assert fit.solve(adj, word, mode)["count"] == sum(
                    k
                    for w, k in histogram.items()
                    if all(a in (b, "?") for a, b in zip(word, w, strict=True))
                )
                num += 1
    for bad in ([], [[0]], [[1], []], [[], []], [[1, 1], [0]], [[True], [0]]):
        try:
            fit.solve(bad)
        except ValueError:
            continue
        raise AssertionError("bad graph accepted")
    return num


def certificates(folder):
    cases = {
        "butane": ([[1], [0, 2], [1, 3], [2]], (3, 3, 1)),
        "four": (methyl_ring(4, []), (0, 0, 0)),
        "six": (methyl_ring(6, [0, 1, 2, 3]), (32, 18, 0)),
    }
    for word in ("", "1", "12", "121", "123", "Y", "1231", "1234", "12312"):
        cases["cells-" + (word or "empty")] = (
            g.ports(sorted(g.cages(g.cell_path(word)))),
            (
                2,
                0 if word == "1231" else 2,
                0 if word in ("1231", "123", "1234") else 2,
            ),
        )
    results = {}
    for name, (adj, expected) in cases.items():
        got = []
        for mode, c in zip(fit.MODES, expected, strict=True):
            result = fit.solve(adj, mode=mode, export=folder / name / mode)
            assert result["count"] == c
            if result["coordinates"]:
                assert g.ports(result["coordinates"]) == list(map(sorted, adj))
            got.append(c)
        results[name] = got
    return results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--export", type=Path)
    args = p.parse_args()
    if not __debug__:
        p.error("enable assertions")
    with TemporaryDirectory() as temp:
        folder = args.export or Path(temp) / "cases"
        folder.mkdir(parents=True)
        print(
            json.dumps(
                {
                    "boxes": boxes(),
                    "rooted": closures(),
                    "cell_paths": cells(),
                    "random_modes": cross_check(),
                    "mode_counts": certificates(folder),
                },
                indent=2,
            )
        )


if __name__ == "__main__":
    main()
