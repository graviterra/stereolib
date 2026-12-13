"""Optimal readings for local hands of connected O-linked aldohexopyranoses.

Generic, labelled orthographic projection with bond lengths and all incident
angles. A hand is the sign of an ordered tetrahedral volume at C1 through
C5. Output rows encode products of those signs. An instrument reporting
such a product is a mathematical assumption. Nonbonded distances, energy,
preferred numbering and chemistry outside the stated graph are excluded.

JSON has residues N, links [[child,parent,acceptor],...]. Residues start
at zero. Each child C1 donates at most once, to a distinct residue's free
position 2, 3, 4 or 6. Each output bit mask uses index 5*residue+carbon-1.
"""

import argparse
import json
from itertools import combinations
from math import prod
from pathlib import Path

from exact_cover import read_json
from stereo_all_views import bits


def reduction(n, links):
    """The differences obtainable at some view, relative to the global flip."""
    if (
        type(n) is not int
        or n < 1
        or type(links) is not list
        or len(links) not in {n - 1, n}
    ):
        raise ValueError("a connected network with N-1 or N links is required")
    adj = [[] for _ in range(n)]
    endpoints = []
    used = 0
    for j, link in enumerate(links):
        if (
            type(link) is not list
            or len(link) != 3
            or any(type(i) is not int for i in link)
        ):
            raise ValueError("expected integer donor, parent, acceptor")
        a, b, slot = link
        if a == b or not 0 <= a < n or not 0 <= b < n or slot not in (2, 3, 4, 6):
            raise ValueError("invalid inter-residue linkage")
        i, k = 5 * a, 5 * b + min(slot, 5) - 1
        ends = (1 << i) | (1 << k)
        if used & ends:
            raise ValueError("a linkage site is occupied twice")
        used |= ends
        adj[a].append((b, j))
        adj[b].append((a, j))
        endpoints.append((i, k))
    full = (1 << (5 * n)) - 1

    def shore(seed, blocked):
        seen = {seed}
        queue = [seed]
        for a in queue:
            for b, j in adj[a]:
                if j != blocked and b not in seen:
                    seen.add(b)
                    queue.append(b)
        return sum(31 << (5 * i) for i in seen)

    if shore(0, -1) != full:
        raise ValueError("disconnected linkage graph")
    free = full ^ used
    differences = {0} | {1 << i for i in bits(free)}
    bridges = []
    for j, (a, _) in enumerate(endpoints):
        s = shore(a // 5, j)
        if s != full:
            differences.add(s)
            differences.update(s ^ (1 << v) for v in endpoints[j])
            bridges.append((s, endpoints[j]))
    differences.update(a ^ b for (a, _), (b, _) in combinations(bridges, 2))
    return free, bridges, differences | {full ^ m for m in differences}


def matching(free, diffs):
    """Find a perfect matching that crosses every large split.

    The conditional expected number of uncut splits is an integer count
    divided by (remaining - 1)!!. At each step keep that count smaller
    than the denominator. One dummy allows an odd number of sites.
    """
    vertices = free
    if free.bit_count() % 2:
        vertices |= 1 << free.bit_length()
    pending = {
        d & free
        for d in diffs
        if 3 <= (d & free).bit_count() <= free.bit_count() - 3
        and (d & free).bit_count() % 2 == 0
    }
    size = vertices.bit_count()
    counts = {k: prod(range(1, k, 2)) for k in range(0, size + 1, 2)}
    pairs = []
    while vertices:
        x = vertices & -vertices
        remaining = vertices.bit_count() - 2
        for j in bits(vertices ^ x):
            pair = x | (1 << j)
            unmet = {w & ~pair for w in pending if w & pair in (0, pair)}
            bad = 0
            for w in unmet:
                k = w.bit_count()
                bad += counts[k] * counts[remaining - k]
                if bad >= counts[remaining]:
                    break
            if bad < counts[remaining]:
                pending = unmet
                vertices ^= pair
                pairs.append(pair & free)
                break
        else:
            raise ArithmeticError("matching certificate failed")
    # Convert one real pair into two singleton readings, ensuring that
    # at least two distinct positions have their absolute sign known.
    j = next(i for i, t in enumerate(pairs) if t.bit_count() == 2)
    cut = pairs.pop(j)
    return [1 << i for i in bits(cut)] + pairs


def parity_rows(n, free, bridges):
    if n > 1 and not bridges:
        complement = ((1 << (5 * n)) - 1) ^ free
        row = free | (complement & -complement if free.bit_count() % 2 else 0)
        return [1, row]
    columns = [1, 2, 3, 1, 1] * n
    for label, (_, endpoints) in enumerate(bridges, 1):
        for i in endpoints:
            columns[i] ^= label
    return [1] + [
        sum(1 << j for j, t in enumerate(columns) if t >> i & 1)
        for i in range(max(2, len(bridges).bit_length()))
    ]


def design(n, links):
    free, bridges, diffs = reduction(n, links)
    rows = {
        "individual": [1 << i for i in bits(free)],
        "individual_or_pair": matching(free, diffs),
        "parities": parity_rows(n, free, bridges),
    }
    for name, tests in rows.items():
        if any(x and not any((x & q).bit_count() % 2 for q in tests) for x in diffs):
            raise ArithmeticError(f"{name} misses a feasible difference")
    return {
        "residues": n,
        "linkage_bridges": len(bridges),
        "differences_including_zero": len(diffs),
        "readings": {
            name: [[[j // 5, j % 5 + 1] for j in bits(q)] for q in tests]
            for name, tests in rows.items()
        },
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    data = read_json(parser.parse_args().input)
    if type(data) is not dict or set(data) != {"residues", "links"}:
        raise ValueError("expected residues and links")
    print(json.dumps(design(data["residues"], data["links"]), indent=2))
