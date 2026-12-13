"""Compare leaf counts to exact search on all labelled trees through six pieces."""

import argparse
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from clique_tree_distances import panel
from stereo_all_views import cross, dot, sub


def trees(n):
    if n == 1:
        yield []
        return
    for word in product(range(n), repeat=n - 2):
        pending = set(range(n))
        edges = []
        for k, y in enumerate(word):
            x = min(pending - set(word[k:]))
            pending.remove(x)
            edges.append([x, y])
        yield [*edges, sorted(pending)]


def instance(n, links):
    # All interfaces have two labels in common. Only the third changes.
    pieces = [[0, 1, n + 2 * i + 1, n + 2 * i + 2] for i in range(n)]
    for j, (a, b) in enumerate(links):
        for i in (a, b):
            pieces[i].append(j + 2)
    return {"pieces": pieces, "links": links}


def cuts(data):
    sides = []
    for j, (a, b) in enumerate(data["links"]):
        side = {a}
        while True:
            before = len(side)
            for k, edge in enumerate(data["links"]):
                if j != k and side.intersection(edge):
                    side.update(edge)
            if len(side) == before:
                break
        assert b not in side
        sides.append(side)
    return sides


def observations(data, sides):
    owners = {}
    for i, piece in enumerate(data["pieces"]):
        for atom in piece:
            owners.setdefault(atom, set()).add(i)
    return {
        (x, y): sum(
            1 << j
            for j, s in enumerate(sides)
            if (owners[x] <= s and owners[y].isdisjoint(s))
            or (owners[y] <= s and owners[x].isdisjoint(s))
        )
        for x, y in combinations(sorted(owners), 2)
    }


def cover(observed):
    # Shortest paths over all subsets, allowing every possible atom pair.
    costs = {0: 0}
    for mask in set(observed.values()):
        for start, c in list(costs.items()):
            costs[start | mask] = min(costs.get(start | mask, c + 1), c + 1)
    return costs


def check(data, sides, obs, costs):
    if "products" in data:
        required = sum(
            1 << j
            for j, side in enumerate(sides)
            if any(sum(i in side for i in word) % 2 for word in data["products"])
        )
    else:
        required = (1 << len(sides)) - 1

    def apply(mask, pairs):
        for edge in pairs:
            mask &= ~obs[tuple(sorted(edge))]
        return mask

    left = apply(required, data.get("known", []))
    record = panel(data)
    assert not apply(left, record["pairs"])
    assert record["minimum"] == min(c for mask, c in costs.items() if not left & ~mask)


def exact(data, obs, rng):
    """Assemble every metric word and compare every pair of atom readings."""
    bags = data["pieces"]
    xyz = [
        tuple(rng.randrange(-500, 501) for _ in range(3))
        for _ in range(1 + max(map(max, bags)))
    ]
    sides = cuts(data)
    measurements = {edge: {} for edge in obs}
    for word in range(1 << len(sides)):
        q = list(xyz)
        # Reflect in the current frame of the cut, in arbitrary edge order.
        for j, (a, b) in enumerate(data["links"]):
            if not word >> j & 1:
                continue
            tri = set(bags[a]) & set(bags[b])
            x, y, z = (q[i] for i in tri)
            axis = cross(sub(x, z), sub(y, z))
            level = dot(z, axis)
            for atom in set().union(*(bags[i] for i in sides[j])) - tri:
                factor = Fraction(2 * (dot(q[atom], axis) - level), dot(axis, axis))
                q[atom] = tuple(
                    x - factor * y for x, y in zip(q[atom], axis, strict=True)
                )
        for (x, y), mask in obs.items():
            delta = sub(q[x], q[y])
            answer = dot(delta, delta)
            store = measurements[x, y]
            assert store.setdefault(word & mask, answer) == answer
    for edge, values in measurements.items():
        assert len(set(values.values())) == 1 << obs[edge].bit_count()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--example", type=Path)
    args = parser.parse_args()
    rng = Random(20349)
    tally = queries = 0
    for n in range(1, 7):
        for edges in trees(n):
            data = instance(n, edges)
            sides = cuts(data)
            obs = observations(data, sides)
            costs = cover(obs)
            tally += 1
            check(data, sides, obs, costs)
            for mask in range(1 << (n - 1)):
                # Every possible subset of links is the boundary of a product.
                word = [
                    i for j, edge in enumerate(edges) if mask >> j & 1 for i in edge
                ]
                check(dict(data, products=[word]), sides, obs, costs)
                queries += 1
            known = [list(rng.choice(list(obs))) for _ in range(2)]
            words = [[rng.randrange(n) for _ in range(4)] for _ in range(3)]
            check(dict(data, known=known, products=words), sides, obs, costs)
    sample = instance(7, [[0, 1], [0, 2], [0, 3], [1, 4], [1, 5], [3, 6]])
    for data in (sample, instance(6, [[0, i] for i in range(1, 6)])):
        exact(data, observations(data, cuts(data)), rng)
    for bad in (
        dict(sample, products=[[1]]),
        dict(sample, known=[[0, 99]]),
        {
            "pieces": [[0, 1, 2, 3], [0, 1, 4, 5], [0, 1, 2, 6]],
            "links": [[0, 1], [0, 2]],
        },
        {
            "pieces": [[0, 1, 2, 3], [1, 2, 3, 4], [0, 2, 3, 4]],
            "links": [[0, 1], [1, 2]],
        },
    ):
        try:
            panel(bad)
        except ValueError:
            continue
        raise AssertionError("invalid tree accepted")
    if args.example:
        with args.example.open("x") as f:
            f.write(json.dumps(sample, indent=2) + "\n")
    print(
        json.dumps(
            {"trees": tally, "all_edge_subsets": queries, "sample": panel(sample)},
            indent=2,
        )
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    main()
