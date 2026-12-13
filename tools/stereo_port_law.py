"""Find the first distinguishing draw without listing constitutional symmetries.

Use the 2D inputs of stereo_graph_law with at least one single bond, isolated
double bonds and no saturated branch points. Distinct constitutions count as
disjoint observations. The reported distance is a sum over tuple orbits of
squared probability differences times the order of each tuple's stabilizer.
For one constitution this equals the squared tensor distance times the order
of the constitutional group. Only maps with positive overlap are computed.
"""

import argparse
import json
from collections import Counter, defaultdict
from math import lcm
from pathlib import Path

if __package__:
    from .stereo_graph_law import _difference, _population
else:
    from stereo_graph_law import _difference, _population


def _transitions(mol, sites, word):
    """Each directed single edge has four ordered continuations.

    They reverse it, turn at its tail, or cross the double bond at its
    tail to the same or opposite side. Absence of a heavy port is explicit.
    """
    singles = [[] for _ in mol.GetAtoms()]
    for bond in mol.GetBonds():
        if bond.GetBondTypeAsDouble() == 1:
            a, b = bond.GetBeginAtomIdx(), bond.GetEndAtomIdx()
            singles[a].append(b)
            singles[b].append(a)
    if any(len(row) > 2 for row in singles):
        raise ValueError("saturated branch point outside port domain")
    opposite = {}
    for i, site in enumerate(sites):
        for u, v in (site.ends, site.ends[::-1]):
            if u in opposite or not singles[u]:
                raise ValueError("expected isolated internal double bonds")
            opposite[u] = (v, (word >> i) & 1)
    ports = [sorted(row) for row in singles]
    table = {}
    for u, row in enumerate(ports):
        for j, a in enumerate(row):
            turn = (u, row[1 - j]) if len(row) == 2 else None
            across = [None, None]
            if u in opposite:
                v, parity = opposite[u]
                for k, b in enumerate(ports[v]):
                    across[j ^ parity ^ k] = (v, b)
            table[u, a] = ((a, u), turn, *across)
    if not table:
        raise ValueError("at least one single bond required")
    return table


def _tour(table, start):
    """Return a rooted presentation and its vertex order in the input."""
    edges = [start]
    seen = {start}
    atoms = {}
    signature = []
    for edge in edges:
        u, v = edge
        signature.extend(
            (atoms.setdefault(u, len(atoms)), atoms.setdefault(v, len(atoms)))
        )
        for step in table[edge]:
            if step is None:
                signature.extend((-1, -1))
                continue
            if step not in seen:
                edges.append(step)
                seen.add(step)
            x, y = step
            signature.extend(
                (atoms.setdefault(x, len(atoms)), atoms.setdefault(y, len(atoms)))
            )
    if len(seen) != len(table):
        raise ArithmeticError("port traversal did not reach every single bond")
    return tuple(signature), tuple(atoms)


def _overlaps(sources, targets):
    # Choose one root on each source and try every possible image. Every
    # state transporter occurs exactly once for its source and target.
    queries = defaultdict(list)
    for table, weight in sources:
        root = max(table, key=lambda e: sum(s is not None for s in table[e]))
        signature, order = _tour(table, root)
        queries[signature].append((order, weight))
    totals = Counter()
    for table, weight in targets:
        for root in table:
            signature, target = _tour(table, root)
            for source, count in queries.get(signature, ()):
                mapping = [None] * len(source)
                for i, j in zip(source, target, strict=True):
                    mapping[i] = j
                totals[tuple(mapping)] += count * weight
    return totals


def compare_by_ports(left, right, left_counts=None, right_counts=None):
    """Return a transporting map or a positive stabilizer-weighted distance."""
    a, sa, x = _population(left, left_counts)
    b, sb, y = _population(right, right_counts)
    nx, ny = sum(x.values()), sum(y.values())
    total = lcm(nx, ny)
    p = [(_transitions(a, sa, s), c * (total // nx)) for s, c in x.items()]
    q = [(_transitions(b, sb, s), c * (total // ny)) for s, c in y.items()]
    pq = _overlaps(p, q)
    norm = sum(c * c for _, c in p + q)
    result = {"left_states": len(p), "right_states": len(q), "matching_maps": len(pq)}
    for mapping, dot in pq.items():
        if 2 * dot == norm:
            return dict(result, map=mapping, first_difference=None)
    terms = Counter(_overlaps(p, p).values()) + Counter(_overlaps(q, q).values())
    for dot in pq.values():
        terms[dot] -= 2
    k, distance = _difference(terms, 1, total)
    return dict(
        result, map=None, first_difference=k, weighted_squared_distance=distance
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("left", type=Path)
    parser.add_argument("right", type=Path)
    args = parser.parse_args()
    try:
        print(json.dumps(compare_by_ports(args.left, args.right), indent=2))
    except (ValueError, OSError, ArithmeticError, RuntimeError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
