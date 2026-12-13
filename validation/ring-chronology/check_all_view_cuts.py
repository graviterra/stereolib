"""Check all connected labelled graphs on 2 to 5 vertices, and enumerate
depths independently for exact integral examples and random frameworks.
"""

import argparse
import json
import sys
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_all_views import (
    Framework,
    analyse,
    bits,
    canonical,
    cross,
    dot,
    minimal,
    panel,
    regions,
    structural_differences,
    sub,
)


def components(n, edges, omit=0):
    parent = list(range(n))
    for a, b in edges:
        if (1 << a | 1 << b) & omit:
            continue
        src, dst = parent[a], parent[b]
        parent = [dst if j == src else j for j in parent]
    return len({k for i, k in enumerate(parent) if not omit >> i & 1})


def crossing_check(fw):
    """Direct cut enumeration, without the spanning tree fingerprints."""
    full = (1 << len(fw.xyz)) - 1
    bridges = {
        j
        for j in range(len(fw.edges))
        if components(len(fw.xyz), fw.edges[:j] + fw.edges[j + 1 :]) > 1
    }
    acceptable = set()
    for s in range(1 + full):
        boundary = [j for j, (u, v) in enumerate(fw.edges) if (s >> u ^ s >> v) & 1]
        if len(boundary) <= 1 or (
            len(boundary) == 2
            and (
                bridges.issuperset(boundary)
                or len(set(fw.edges[boundary[0]] + fw.edges[boundary[1]])) == 3
            )
        ):
            acceptable.add(s & fw.site_mask)
    assert structural_differences(fw) == acceptable
    subset = fw.site_mask
    count = 0
    while True:
        rows = minimal(x & subset for x in acceptable)
        assert all(not (u & v) for u, v in combinations(rows, 2))
        assert panel(rows).bit_count() == len(rows)
        count += 1
        if not subset:
            break
        subset = (subset - 1) & fw.site_mask
    return count


def set_partitions(n):
    """Restricted-growth strings, one for each partition."""
    rows = [(0,)]
    for _ in range(1, n):
        rows = [(*row, k) for row in rows for k in range(max(row) + 2)]
    return rows


def colours_rank(red, blue):
    """Rank of [red indicators, blue indicators, powers of two] modulo a prime."""
    r, b = max(red) + 1, max(blue) + 1
    if min(r, b) < 2:
        return 0
    n = len(red)
    dim = n + 1 - r - b
    if (
        dim < 1
        or components(r + b, list(zip(red, [r + t for t in blue], strict=True))) != 1
    ):
        return 0
    # Enough to test maximal applicable d. Smaller d uses a prefix.
    # Delete one redundant blue indicator.
    matrix = [
        [int(a == j) for j in range(r)]
        + [int(t == j) for j in range(1, b)]
        + [1 << (i * k) for k in range(1, dim + 1)]
        for i, (a, t) in enumerate(zip(red, blue, strict=True))
    ]
    prime = 1000000007
    for j in range(n):
        pivot = next(i for i in range(j, n) if matrix[i][j] % prime)
        matrix[j], matrix[pivot] = matrix[pivot], matrix[j]
        inv = pow(matrix[j][j], -1, prime)
        for i in range(j + 1, n):
            q = matrix[i][j] * inv % prime
            matrix[i] = [
                (a - q * b) % prime for a, b in zip(matrix[i], matrix[j], strict=True)
            ]
    return 1


def dyadic():
    return {
        n: sum(colours_rank(a, b) for a, b in product(set_partitions(n), repeat=2))
        for n in range(4, 7)
    }


def check_connectivity():
    graphs = partitions = site_sets = 0
    for n in range(2, 6):
        potential = list(combinations(range(n), 2))
        for mask in range(1 << len(potential)):
            edges = [potential[j] for j in bits(mask)]
            if components(n, edges) != 1:
                continue
            graphs += 1
            cut = min(
                (s.bit_count() for s in range(1 << n) if components(n, edges, s) >= 2),
                default=None,
            )
            bound = None
            for split in range(1 << len(edges)):
                partitions += 1
                r = components(n, [e for j, e in enumerate(edges) if split >> j & 1])
                b = components(
                    n, [e for j, e in enumerate(edges) if not split >> j & 1]
                )
                if min(r, b) > 1:
                    size = n + 2 - r - b
                    bound = size if bound is None else min(bound, size)
            assert bound == cut
            fw = Framework(
                {
                    "xyz": [[i, i**2, i**3] for i in range(n)],
                    "edges": list(map(list, edges)),
                }
            )
            site_sets += crossing_check(fw)
    return {
        "connected_labelled_graphs": graphs,
        "ordered_colourings": partitions,
        "sets_of_sites": site_sets,
    }


def brute(fw, p):
    """Enumerate heights along a tree then test every distance in the square."""
    src = [dot(p, x) for x in fw.xyz]
    diff = [abs(src[u] - src[v]) for u, v in fw.tree]
    check = set(fw.edges)
    for neighbours in fw.adj:
        check.update(combinations((u for u, _ in neighbours), 2))
    lifts = set()
    for choices in product(*(sorted({k, -k}) for k in diff)):
        z = [0] * len(src)
        for (u, v), d in zip(fw.tree, choices, strict=True):
            z[v] = z[u] + d
        if all(abs(z[u] - z[v]) == abs(src[u] - src[v]) for u, v in check):
            lifts.add(tuple(z))
    return lifts


def inverse_test(data, extra=()):
    fw = Framework(data)
    count = 0
    for p, signs in [(r.axis, r.signs) for r in regions(fw)] + [
        (v, fw.at(v)) for v in extra
    ]:
        recovered = {tuple(fw.lift(p, s)) for s in signs}
        assert len(recovered) == len(signs)
        assert recovered == brute(fw, p)
        count += 1
    return count


def cycle(xyz):
    return {"xyz": xyz, "edges": [[i, (i + 1) % len(xyz)] for i in range(len(xyz))]}


def explicit(save):
    chair = cycle(
        [[0, 0, 0], [1, 1, 1], [2, 2, 0], [3, 1, -1], [2, 0, -2], [1, -1, -1]]
    )
    octagon = cycle(
        [
            [0, 0, 0],
            [17, -2, 0],
            [27, 8, 1],
            [30, 22, 1],
            [18, 35, 3],
            [-3, 34, 3],
            [-15, 25, 2],
            [-11, 11, 2],
        ]
    )
    cases = {"chair": chair, "octagon": octagon}
    test = cycle(
        [
            [x, y, z - int(i in (4, 5, 6, 7))]
            for i, (x, y, z) in enumerate(octagon["xyz"])
        ]
    )
    for i in (0, 2, 4, 6):
        x, y, z = test["xyz"][i]
        test["edges"].append([i, len(test["xyz"])])
        test["xyz"].append([x + 5, y + 3, z + 5])
    cases["four-hands"] = test
    result = {}
    for name, data in cases.items():
        fw = Framework(data)
        inverse_test(data)
        axes = [r.axis for r in regions(fw) if len(r.signs) > 2]
        result[name] = analyse(fw)
        result[name]["ambiguous_axes"] = axes
        if save:
            (save / f"{name}.json").write_text(json.dumps(data, indent=2) + "\n")
        if name == "chair":
            assert set(axes) == {(1, -2, 1), (2, -1, 1), (1, -1, 2)}
            p = (1, -2, 1)
            assert {tuple(fw.lift(p, k)) for k in fw.at(p)} == {
                (0, 0, x, 0, 0, y) for x, y in product((-2, 2), repeat=2)
            }
        elif name == "octagon":
            assert axes == [(0, 0, 1)]
            for (a, b), (c, d) in combinations(fw.edges, 2):
                if len({a, b, c, d}) == 4:
                    v = fw.xyz
                    assert (
                        dot(sub(v[a], v[b]), cross(sub(v[c], v[d]), sub(v[a], v[c])))
                        != 0
                    )
            assert len(fw.at((0, 0, 1))) == 4
        else:
            rows = {f & fw.site_mask for f in fw.at((0, 0, 1))}
            assert len(rows) == 6
            assert panel(rows).bit_count() == 2
            assert panel(a ^ b for a, b in combinations(rows, 2)).bit_count() == 3
    return result


def random_tests():
    rng = Random(23169)
    grid = {canonical(x) for x in product(range(-1, 2), repeat=3) if any(x)}
    total = 0
    for _ in range(150):
        n = rng.randrange(2, 9)
        xyz = rng.sample(list(product(range(3), repeat=3)), n)
        edges = [[j, rng.randrange(j)] for j in range(1, n)]
        edges.extend(
            [a, b]
            for a, b in combinations(range(n), 2)
            if [b, a] not in edges and rng.random() < 0.22
        )
        data = {"xyz": list(map(list, xyz)), "edges": edges}
        total += inverse_test(data, sorted(grid))
        fw = Framework(data)
        crossing_check(fw)
        seen = {0}
        for r in regions(fw):
            seen.update((a ^ b) & fw.site_mask for a, b in combinations(r.signs, 2))
        optimum = min(
            s.bit_count() for s in range(1 << n) if all(not d or d & s for d in seen)
        )
        assert len(analyse(fw)["uniform_panel"]) == optimum
    return total


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export", type=Path)
    folder = parser.parse_args().export
    if folder:
        folder.mkdir(parents=True, exist_ok=False)
    print(
        json.dumps(
            {
                "explicit": explicit(folder),
                "dyadic_ranks": dyadic(),
                "graphs": check_connectivity(),
                "random_views": random_tests(),
            },
            indent=2,
        )
    )
