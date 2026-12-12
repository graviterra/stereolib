#!/usr/bin/env python3
"""Infer partial indexed E/Z words in an edge-on alkene network.

JSON input has an integer "vertices" and an "edges" array. Each edge is
[u, v, height_class, reading], where reading is "E", "Z", or "?".
A class denotes one common positive height magnitude. Distinct classes
must be rationally independent. The projected carbon continuations are
senior at both ends.
"""
import argparse
import json
import sys


def _components(adjacency):
    component = [-1] * len(adjacency)
    parity = [0] * len(adjacency)
    count = 0
    for root in range(len(adjacency)):
        if component[root] != -1:
            continue
        component[root] = count
        queue = [root]
        for u in queue:
            for v, bit, edge in adjacency[u]:
                if component[v] == -1:
                    component[v] = count
                    parity[v] = parity[u] ^ bit
                    queue.append(v)
                elif (parity[u] ^ parity[v]) != bit:
                    return None, None, edge
        count += 1
    return component, parity, count


def infer(vertices, edges):
    """Return possible letters per edge and the joint completion count as a power of two."""
    if type(vertices) is not int or vertices < 0 or not isinstance(edges, (list, tuple)):
        raise ValueError("expected a nonnegative vertex count and an edge array")
    all_edges = [[] for _ in range(vertices)]
    classes = {}
    for i, row in enumerate(edges):
        if not isinstance(row, (list, tuple)) or len(row) != 4:
            raise ValueError("each edge needs two vertices, a height class, and a reading")
        u, v, group, reading = row
        if any(type(x) is not int or not 0 <= x < vertices for x in (u, v)):
            raise ValueError("edge endpoint outside the junction graph")
        if not isinstance(group, str) or not group or reading not in ("E", "Z", "?"):
            raise ValueError("expected a named height class and reading E, Z, or ?")
        classes.setdefault(group, []).append(i)
        all_edges[u].append((v, 0, i))
        all_edges[v].append((u, 0, i))
    _, _, base_count = _components(all_edges)

    letters = ["?"] * len(edges)
    bits = 0
    for group, indices in classes.items():
        required = [[] for _ in range(vertices)]
        for i, (u, v, edge_group, reading) in enumerate(edges):
            if group == edge_group and reading == "?":
                continue
            bit = int(group == edge_group and reading == "E")
            required[u].append((v, bit, i))
            required[v].append((u, bit, i))
        component, parity, count = _components(required)
        if component is None:
            return {"feasible": False, "conflict_class": group, "conflict_edge": count}
        bits += count - base_count
        for i in indices:
            u, v = edges[i][:2]
            if component[u] == component[v]:
                letters[i] = "E" if parity[u] != parity[v] else "Z"
    return {"feasible": True, "letters": letters, "log2_completions": bits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=argparse.FileType("r"), default=sys.stdin, nargs="?")
    args = parser.parse_args()
    try:
        data = json.load(args.input)
        result = infer(data["vertices"], data["edges"])
    except (TypeError, ValueError, KeyError) as exc:
        parser.error(str(exc))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
