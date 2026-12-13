"""Minimum atom distances to determine relative local hands in every view.

A hand means the sign of a fixed ordered independent triple of outgoing
bonds at a marked site. Distances alone never select an absolute mirror.
With --product give the sites of one even sign product instead. Optional
JSON field "known" lists extra observed pairs whose answers can differ
across lifts. They are applied as additional comparisons in each view.

Graph-only input gives the generic minimum. Integer xyz gives the minimum
at those coordinates, including exact symmetries. The generic sign groups
describe all products, not all joint sign assignments in a single view.
"""

import argparse
import json
from itertools import combinations, pairwise
from pathlib import Path

from atom_distance_panels import (
    Demand,
    adjacency,
    bits,
    bond_graph,
    candidate_pairs,
    demands,
    graph_constraints,
    line_constraints,
    neighbours,
    normalized,
    optimal,
    order,
    packing,
    render,
    satisfies,
    weight,
)
from exact_cover import read_json
from stereo_all_views import Framework, canonical, cross, dot, regions
from view_centroid_distances import factors


def site_mask(indices, n):
    if (
        type(indices) is not list
        or any(type(i) is not int or not 0 <= i < n for i in indices)
        or len(set(indices)) != len(indices)
    ):
        raise ValueError("expected distinct site indices")
    return sum(1 << i for i in indices)


def nonconstant(change, marked, product):
    if product is not None:
        return (change & product).bit_count() % 2 == 1
    return change & marked not in (0, marked)


def groups(marked, changes):
    """Coarsest partition on which every change is constant."""
    classes = [marked] if marked else []
    for change in changes:
        classes = [part for g in classes for part in (g & change, g & ~change) if part]
    return [list(bits(m)) for m in sorted(classes)]


def relative_demands(adj, marked, known, product):
    extra = adjacency(len(adj), known)
    reqs = []
    changes = set()
    for d in demands(adj):
        if d.met(extra):
            continue
        # A star clique touches the shore iff its centre is there or
        # at the unique outside bond neighbour of the shore.
        change = marked & (d.shore | neighbours(adj, d.shore))
        changes.add(change)
        if nonconstant(change, marked, product):
            reached = neighbours(extra, d.shore) & d.targets
            reqs.append(
                Demand(d.shore, d.targets ^ reached, d.count - reached.bit_count())
            )
    return reqs, groups(marked, changes)


def pairing(adj, sequence, pack):
    """Select one arm neighbour per packed shore and match opposite halves."""
    choices = set()
    for d in pack:
        x = neighbours(adj, d.shore).bit_length() - 1
        choices.add(max(bits(adj[x] & d.shore), key=lambda i: adj[i].bit_count()))
    leaves = [v for v in sequence if v in choices]
    h = len(leaves) // 2
    if h == 0:
        return []
    path = [leaves[0], *leaves[2 * h :], leaves[h]]
    return normalized(
        list(pairwise(path))
        + list(zip(leaves[1:h], leaves[h + 1 : 2 * h], strict=True))
    )


def geometric_constraints(fw, pairs, marked, product):
    """Only compare lifts whose target signs differ. Each site has rank three."""
    for reg in regions(fw):
        if len(reg.signs) <= 2:
            continue
        whole = max(reg.signs)
        flips = [m for m in reg.signs if m < (m ^ whole)]
        heights = {m: fw.lift(reg.axis, m) for m in flips}
        if reg.kind == "circle":
            u = next(u for u in fw.directions if dot(u, reg.axis) == 0)
            second = canonical(cross(u, reg.axis))
            others = {m: fw.lift(second, m) for m in flips}
        for i, j in combinations(flips, 2):
            if not nonconstant(i ^ j, marked, product):
                continue
            x, y = heights[i], heights[j]
            if reg.kind == "circle":
                first = factors(x, y)
                last = factors(others[i], others[j])
                yield from line_constraints(*zip(first, last, strict=True), pairs)
            else:
                yield sum(
                    1 << k
                    for k, (a, b) in enumerate(pairs)
                    if abs(x[b] - x[a]) != abs(y[b] - y[a])
                )


def design(data, *, product=None):
    if type(data) is not dict:
        raise ValueError("expected a graph")
    model = data.copy()
    known = model.pop("known", [])
    if "xyz" in model:
        fw = Framework(model)
        adj = adjacency(len(fw.xyz), fw.edges)
        marked = fw.site_mask
    else:
        fw = None
        sites = model.pop("sites", None)
        adj = bond_graph(model)
        eligible = sum(1 << i for i, row in enumerate(adj) if row.bit_count() >= 3)
        marked = eligible if sites is None else site_mask(sites, len(adj))
        if marked & ~eligible:
            raise ValueError("site has degree below three")
    sequence = order(adj)
    adjacency(len(adj), known)
    known = normalized(known)
    if any((adj[a] >> b & 1) or adj[a] & adj[b] for a, b in known):
        raise ValueError("known distance already supplied by local data")
    if product is not None:
        product = site_mask(product, len(adj))
        if product & ~marked or product.bit_count() % 2:
            raise ValueError("a product must contain an even number of marked sites")
    reqs, classes = relative_demands(adj, marked, known, product)
    pack = packing(reqs)
    attempt = pairing(adj, sequence, pack)
    lower = weight(pack)
    fixed = set(known)
    prefix = (1 << len(known)) - 1

    def constraints(pairs):
        if fw is None:
            yield from graph_constraints(reqs, pairs)
        else:
            for row in geometric_constraints(fw, known + pairs, marked, product):
                if not row & prefix:
                    yield row >> len(known)

    if (
        len(attempt) == lower
        and not fixed.intersection(attempt)
        and satisfies(adj, reqs, attempt)
        and (fw is None or all(constraints(attempt)))
    ):
        pairs = attempt
    else:
        choices = [e for e in candidate_pairs(adj) if e not in fixed]
        pairs = optimal(constraints(choices), choices)
    if len(pairs) < lower or not satisfies(adj, reqs, pairs):
        raise ArithmeticError("relative distance certificate failed")
    return {
        "scope": "generic" if fw is None else "given_coordinates",
        "marked": list(bits(marked)),
        "target": "relative_hands" if product is None else list(bits(product)),
        "known": known,
        "generic_groups_before_additions": classes,
        **render(pack, reqs, pairs),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--product", nargs="+", type=int)
    args = parser.parse_args()
    print(json.dumps(design(read_json(args.input), product=args.product), indent=2))
