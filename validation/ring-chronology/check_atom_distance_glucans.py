"""Check the three formulas for ordinary distances on O-linked sugars.

Compare every labelled linkage through four residues with the graph cuts.
Verify archived models separately at their actual coordinates, including the
77-atom major host and both hydrogen conventions for the model glucans.
"""

import argparse
import json
import sys
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from atom_distance_panels import adjacency, demands, geometric, graph, neighbours
from check_glycan_view_panels import expanded
from hand_distance_panels import design
from stereo_all_views import Framework, regions


def variants(n, links):
    base = expanded(n, links)
    size = len(base.xyz)
    edges = list(base.edges)
    yield size, edges
    carbon6 = [next(v for v, _ in base.adj[5 * j + 4] if v >= 6 * n) for j in range(n)]
    leaves = [i for i, adj in enumerate(base.adj) if len(adj) == 1]
    protons = [*leaves, *range(5 * n), *carbon6, *carbon6]
    yield size + len(protons), edges + [(p, size + i) for i, p in enumerate(protons)]


def changes(adj, sites):
    mask = sum(1 << i for i in sites)
    return {mask} | {mask & (d.shore | neighbours(adj, d.shore)) for d in demands(adj)}


def rank(rows):
    pivots = {}
    for row in rows:
        while row:
            k = row.bit_length()
            if k in pivots:
                row ^= pivots[k]
            else:
                pivots[k] = row
                break
    return len(pivots)


def cycle_sites(n, links):
    """A link has an alternative route precisely when on the sole cycle."""
    result = set()
    for j, (a, b, k) in enumerate(links):
        seen = {a}
        while True:
            larger = seen | {
                z
                for i, (p, q, _) in enumerate(links)
                if i != j and (p in seen or q in seen)
                for z in (p, q)
            }
            if larger == seen:
                break
            seen = larger
        if b in seen:
            result.update([5 * a, 5 * b + min(5, k) - 1])
    return result


def check(n, links, rng):
    free = 5 * n - 2 * len(links)
    doubles = n - sum(k == 6 for _, _, k in links)
    common = cycle_sites(n, links)
    for full, (size, edges) in enumerate(variants(n, links)):
        perm = list(range(size))
        rng.shuffle(perm)
        data = {"vertices": size, "edges": [[perm[x], perm[y]] for x, y in edges]}
        whole = graph(data)
        expected = free + (n + 1) // 2 if full else (free + doubles + 1) // 2
        assert whole["minimum"] == whole["endpoint_lower_bound"] == expected
        data["sites"] = perm[: 5 * n]
        local = design(data)
        assert local["minimum"] == local["endpoint_lower_bound"] == (free + 1) // 2
        blocks = local["generic_groups_before_additions"]
        assert [set(b) for b in blocks if len(b) > 1] == (
            [{perm[i] for i in common}] if common else []
        )
        rows = changes(adjacency(size, data["edges"]), data["sites"])
        assert rank(rows) == len(blocks) == 5 * n - max(0, len(common) - 1)


def all_small():
    rng = Random(72861)
    counts = {}
    for n in range(1, 5):
        tally = [0, 0]
        for options in product(
            *[
                [None] + [(a, b, k) for b in range(n) if b != a for k in (2, 3, 4, 6)]
                for a in range(n)
            ]
        ):
            links = [t for t in options if t]
            if len(links) < n - 1 or len({(b, k) for a, b, k in links}) != len(links):
                continue
            seen = {0}
            for _ in range(n):
                for a, b, _ in links:
                    if a in seen or b in seen:
                        seen.update((a, b))
            if len(seen) == n:
                check(n, links, rng)
                tally[len(links) == n] += 1
        counts[n] = tally
    check(6, [[0, 1, 4], [2, 0, 2], [3, 0, 3], [4, 0, 4], [5, 0, 6]], rng)
    assert sum(map(sum, counts.values())) == 17565
    return counts


def readout(data):
    fw = Framework(data)
    marks = fw.site_mask
    by_graph = {"vertices": len(fw.xyz), "edges": data["edges"]}
    graph_result = graph(by_graph)
    group_result = design({**by_graph, "sites": list(fw.sites)})
    whole = geometric(data)
    local = design(data)
    assert whole["pairs"] == graph_result["pairs"]
    assert local["pairs"] == group_result["pairs"]
    assert whole["minimum"] == whole["endpoint_lower_bound"]
    assert local["minimum"] == local["endpoint_lower_bound"]
    # Independently evaluate reported ordinary readings at every stratum
    # representative. The design routines additionally check internal ties.
    diffs = set()
    for reg in regions(fw):
        words = [m & marks for m in reg.signs]
        diffs.update(words)
        if len(words) <= 2:
            continue
        heights = [fw.lift(reg.axis, m) for m in reg.signs]
        for result in (whole, local):
            seen = {}
            for m, h in zip(reg.signs, heights, strict=True):
                key = tuple(abs(h[u] - h[v]) for u, v in result["pairs"])
                if key in seen:
                    old, prior = seen[key]
                    if result is whole:
                        assert h == prior or h == [-a for a in prior]
                    else:
                        assert (m ^ old) & marks in (0, marks)
                seen[key] = m, h
    blocks = local["generic_groups_before_additions"]
    assert rank(diffs) == len(blocks)
    assert all(len({m >> i & 1 for i in group}) == 1 for group in blocks for m in diffs)
    return {
        "atoms": len(fw.xyz),
        "geometry": whole,
        "hands": local,
        "sign_rank": len(blocks),
        "largest_joint_list": max(
            len({m & marks for m in r.signs}) for r in regions(fw)
        ),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("structures", type=Path)
    args = parser.parse_args()
    records = sorted(args.structures.glob("*-input.json"))
    assert len(records) == 20
    out = {}
    for path in records:
        name = path.stem.removesuffix("-input")
        row = readout(json.loads(path.read_text()))
        whole, local, r = (
            row["geometry"]["minimum"],
            row["hands"]["minimum"],
            row["sign_rank"],
        )
        if name == "cyclodextrin-host":
            assert (whole, local, r) == (14, 11, 22)
        elif name.startswith("reference-7"):
            assert (whole, local, r) == (27 if name.endswith("full") else 15, 12, 35)
        elif name.startswith(("linear", "branched")):
            assert (whole, local, r) == (44 if name.endswith("full") else 25, 19, 60)
        else:
            assert (whole, local, r) == (0, 0, 0)
        out[name] = row
    print(json.dumps({"small": all_small(), "molecules": out}, indent=2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("use assertions")
    main()
