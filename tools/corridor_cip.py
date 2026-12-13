"""CIP Rule 1a on saturated carbon paths that separate at the first junction.

Input is a JSON array of carbon neighbour lists (connected, indexed from 0).
Each junction chart uses its listed neighbours, with implicit H last at CH.
With --plan N, give paths incident to a junction distinct lengths >= N.
Chains and cycles without a junction are unchanged. N is a combinatorial
minimum and gives no geometric guarantee.
"""

import argparse
import json
from graphlib import CycleError, TopologicalSorter
from itertools import pairwise
from pathlib import Path

from diamond_geometry import validate


def corridors(adj):
    """For each junction and each neighbour, follow the unique CH2 run."""
    validate(adj)
    runs = {}
    for u, row in enumerate(adj):
        if len(row) < 3:
            continue
        runs[u] = {}
        for v in row:
            path = [u, v]
            while len(adj[path[-1]]) == 2:
                a, b = adj[path[-1]]
                path.append(a if b == path[-2] else b)
            if path[-1] == u:
                raise ValueError(
                    f"path from {u} via {v} returns to {u}, reversal ties Rule 1a"
                )
            runs[u][v] = tuple(path)
    return runs


def canonical(path):
    return min(path, path[::-1])


def priority(adj):
    """Highest priority carbon first. Stop if a deeper comparison is needed."""
    result = {}
    for u, paths in corridors(adj).items():
        keys = {}
        for v, path in paths.items():
            degree = len(adj[path[-1]])
            length = len(path) - 1
            keys[v] = (0, length, -degree) if degree >= 3 else (1, -length, 0)
        if len(set(keys.values())) != len(keys):
            raise ValueError(
                f"first difference unresolved at {u}, need a deeper comparison"
            )
        result[u] = sorted(keys, key=keys.get)
    return result


def plan(adj, minimum=1, orders=None):
    """Distinct total lengths, optionally with prescribed neighbour priorities.

    Return unique undirected paths with a common lower bound no smaller than
    any original length. Treat a path and its reverse as one variable.
    """
    if type(minimum) is not int or minimum < 1:
        raise ValueError("expected a positive minimum length")
    runs = corridors(adj)
    paths = sorted({canonical(p) for group in runs.values() for p in group.values()})
    lower = max([minimum] + [len(p) - 1 for p in paths])
    before = {p: set() for p in paths}
    if orders is not None:
        if set(orders) != set(runs):
            raise ValueError("provide orders for exactly the junctions")
        for u, group in runs.items():
            row = orders[u]
            if sorted(row) != sorted(group):
                raise ValueError(f"invalid order at {u}")
            for a, b in pairwise(row):
                p, q = group[a], group[b]
                leaf1, leaf2 = (len(adj[path[-1]]) == 1 for path in (p, q))
                if leaf1 and not leaf2:
                    raise ValueError(
                        "a path ending in a leaf cannot precede a branch path"
                    )
                if leaf1 == leaf2:
                    shorter, longer = (q, p) if leaf1 else (p, q)
                    before[canonical(longer)].add(canonical(shorter))
    try:
        sequence = list(
            TopologicalSorter({k: sorted(v) for k, v in before.items()}).static_order()
        )
    except CycleError as exc:
        raise ValueError("cyclic length inequalities") from exc
    return [(p, lower + i) for i, p in enumerate(sequence)]


def extend(adj, minimum=1, orders=None):
    """Realize the plan as adjacency. Insert CH2 before the first step of each path."""
    rows = [list(row) for row in adj]
    for path, length in plan(adj, minimum, orders):
        a, b = path[:2]
        extra = length + 1 - len(path)
        if extra:
            chain = [a, *range(len(rows), len(rows) + extra), b]
            rows[a][rows[a].index(b)] = chain[1]
            rows[b][rows[b].index(a)] = chain[-2]
            rows.extend(
                [[chain[i - 1], chain[i + 1]] for i in range(1, len(chain) - 1)]
            )
    return rows


def methyl_priority(n, sites):
    """Rule 1a at singly methylated sites on a simple otherwise bare ring.

    Site indices are zero-based. Return +1 if next precedes previous, -1
    for the reverse and 0 for a constitutional tie. The other ligands
    are methyl, then H. A tie leaves higher sequence rules open.
    """
    if type(n) is not int or n < 3:
        raise ValueError("a ring needs at least three sites")
    marks = set(sites)
    if len(marks) != len(sites) or any(
        type(i) is not int or not 0 <= i < n for i in sites
    ):
        raise ValueError("expected distinct ring sites")
    result = {}
    for i in sites:
        result[i] = 0
        for distance in range(1, (n + 1) // 2):
            diff = ((i + distance) % n in marks) - ((i - distance) % n in marks)
            if diff:
                result[i] = diff
                break
    return result


def lowest_locants(n, sites):
    """Return all minimizing dihedral numberings, as (origin, direction) pairs."""
    methyl_priority(n, sites)
    locants = {}
    for i in range(n):
        for direction in (-1, 1):
            row = tuple(sorted(1 + ((j - i) * direction) % n for j in sites))
            locants.setdefault(row, []).append((i, direction))
    first = min(locants)
    return first, locants[first]


def descriptors(adj, word):
    """One bit per junction in vertex order. Positive determinant in priority order is S."""
    ranks = priority(adj)
    if len(word) != len(ranks) or set(word) - set("01"):
        raise ValueError("need one binary sign per junction")
    labels = {}
    for (u, order), bit in zip(ranks.items(), word, strict=True):
        positions = [adj[u].index(v) for v in order]
        parity = (
            sum(p > q for i, p in enumerate(positions) for q in positions[i + 1 :]) % 2
        )
        labels[u] = "SR"[parity ^ int(bit)]
    return labels


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("adjacency", type=Path)
    parser.add_argument("--plan", type=int, metavar="N")
    parser.add_argument("--word")
    args = parser.parse_args()
    try:
        adj = json.loads(args.adjacency.read_text())
        result = {}
        if args.plan is not None:
            result["path_lengths"] = plan(adj, args.plan)
            adj = extend(adj, args.plan)
            result["adjacency"] = adj
        result["priority"] = priority(adj)
        if args.word is not None:
            result["descriptors"] = descriptors(adj, args.word)
        print(json.dumps(result, indent=2))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))
