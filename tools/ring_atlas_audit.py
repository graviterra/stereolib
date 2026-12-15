"""Audit ordered hands on one complete squared-distance table.

Input JSON has integer xyz triples and undirected edges with zero-based
indices. Use the sites list in its stated order. When absent, infer all
vertices of degree at least three and report this choice. The three
neighbors of each requested center are selected by increasing index.
Single auxiliary tests examine all nonflat neighbor triples at every
other center. The collective test takes its first nonflat triple in
lexicographic order. Neither convention assigns CIP priorities.

The row reader sees only the anchor and the pivot rows. A separate audit
then compares all distances against the coordinates. The assignment
counts hold the full distance table fixed. They count sign words on
the selected hands, not conformers or distinct chemical stereoisomers.
"""

import argparse
import hashlib
import json
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from pathlib import Path


def validate(data):
    if not isinstance(data, dict):
        raise ValueError("expected a JSON object")
    xyz, edges = data.get("xyz"), data.get("edges")
    if not isinstance(xyz, list) or not xyz:
        raise ValueError("xyz must be a nonempty list")
    if any(
        not isinstance(p, list) or len(p) != 3 or any(type(x) is not int for x in p)
        for p in xyz
    ):
        raise ValueError("xyz requires exact integer triples")
    if len(set(map(tuple, xyz))) != len(xyz):
        raise ValueError("duplicate coordinates")

    def valid(i):
        return type(i) is int and 0 <= i < len(xyz)

    if not isinstance(edges, list):
        raise ValueError("edges must be a list of index pairs")
    neighbors = [set() for _ in xyz]
    for edge in edges:
        if not isinstance(edge, list) or len(edge) != 2 or not all(map(valid, edge)):
            raise ValueError(f"invalid edge {edge!r}")
        i, j = edge
        if i == j or i in neighbors[j]:
            raise ValueError(f"loop or repeated edge {edge!r}")
        neighbors[i].add(j)
        neighbors[j].add(i)
    sites = data.get("sites", [i for i, row in enumerate(neighbors) if len(row) >= 3])
    if not isinstance(sites, list) or not all(map(valid, sites)):
        raise ValueError("invalid site indices")
    if len(set(sites)) != len(sites):
        raise ValueError("duplicate site")
    for i in sites:
        if len(neighbors[i]) < 3:
            raise ValueError(f"site {i} has fewer than three neighbors")
    return xyz, neighbors, sites


def squared(x, y):
    return sum((a - b) ** 2 for a, b in zip(x, y, strict=True))


def recover(n, distance):
    """Implement Atlas.seed, pivot, reduce and recover over exact fractions."""
    reads = {}

    def entry(i, j):
        key = (min(i, j), max(i, j))
        if key not in reads:
            reads[key] = distance(*key)
        return reads[key]

    rows = [0]
    anchor = [0] + [entry(0, i) for i in range(1, n)]
    diagonal = list(map(Fraction, anchor))
    terms = []

    def gram(i, j):
        return sum((v[i] * v[j] / d for v, d in terms), Fraction(0))

    for _ in range(3):
        a = next((i for i, d in enumerate(diagonal) if d > 0), None)
        if a is None:
            break
        rows.append(a)
        # The diagonal distance is known to vanish for coordinate data.
        row = [
            Fraction(anchor[a] + anchor[i] - entry(a, i), 2) - gram(a, i)
            if i != a
            else diagonal[a]
            for i in range(n)
        ]
        d = diagonal[a]
        terms.append((row, d))
        diagonal = [r - x * x / d for r, x in zip(diagonal, row, strict=True)]
    if any(diagonal):
        raise ValueError("residual diagonal is nonzero after the three pivots")
    expected = len(rows) * (2 * n - len(rows) - 1) // 2
    if len(reads) != expected:
        raise ValueError("unexpected distance query count")
    norms = [gram(i, i) for i in range(n)]
    table = [[0] * n for _ in range(n)]
    for i, j in combinations(range(n), 2):
        value = norms[i] + norms[j] - 2 * gram(i, j)
        if value.denominator != 1:
            raise ValueError(f"nonintegral reconstruction at {(i, j)}")
        table[i][j] = table[j][i] = value.numerator
    return table, rows, len(reads)


def det3(rows):
    (a, b, c), (d, e, f), (g, h, i) = rows
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def volume(xyz, hand):
    o, *tips = hand
    return det3([[a - b for a, b in zip(xyz[i], xyz[o], strict=True)] for i in tips])


def check_products(table, hands, volumes):
    """The determinant of doubled mixed inner products is 8 times the product."""
    checked = 0
    for i, j in combinations_with_replacement(range(len(hands)), 2):
        a, *left = hands[i]
        b, *right = hands[j]
        gram = [
            [table[x][b] + table[a][y] - table[x][y] - table[a][b] for y in right]
            for x in left
        ]
        if det3(gram) != 8 * volumes[i] * volumes[j]:
            raise ValueError(f"mixed Gram mismatch on centers {a} and {b}")
        checked += 1
    return checked


def components(sites, adjacent):
    """Return sorted center labels per connected component, and edge count."""
    graph = {i: [] for i in sites}
    edges = 0
    for i, j in combinations(sites, 2):
        if adjacent(i, j):
            graph[i].append(j)
            graph[j].append(i)
            edges += 1
    unseen = set(sites)
    groups = []
    for i in sites:
        if i not in unseen:
            continue
        unseen.remove(i)
        pending = [i]
        for j in pending:
            for k in graph[j]:
                if k in unseen:
                    unseen.remove(k)
                    pending.append(k)
        groups.append(sorted(pending))
    return sorted(groups), edges


def visibility(neighbors, sites, hands):
    # A local witness can preserve or reverse every sign in its subset.
    # Each pair visible together must therefore have equal reversal bits.
    # Conversely, the hands in a single subset form a clique, so one bit
    # per component suffices. The coordinate witness and its negative
    # realize the two global choices whenever at least one hand is present.
    support = {h[0]: set(h) for h in hands}
    levels = {}
    for k in range(4, 9):
        groups, edges = components(
            sites, lambda i, j, k=k: len(support[i] | support[j]) <= k
        )
        levels[k] = dict(
            edges=edges,
            components=len(groups),
            assignments=1 << len(groups),
            sizes=sorted(map(len, groups), reverse=True),
        )
    # Even selecting different triples cannot join two components of
    # this supergraph, whose vertices use all available neighbors.
    closed = {i: neighbors[i] | {i} for i in sites}
    blocks, _ = components(sites, lambda i, j: not closed[i].isdisjoint(closed[j]))
    bridges = []
    for a, b in combinations(blocks, 2):
        for i in a:
            for j in b:
                for x in sorted(neighbors[i]):
                    for y in sorted(neighbors[x] & neighbors[j]):
                        bridges.append([i, x, y, j])
    return dict(
        levels=levels,
        global_assignments=2 if sites else 1,
        all_neighbor_overlap_blocks=blocks,
        three_edge_paths_between_blocks=bridges,
    )


def auxiliary(xyz, neighbors, hands, table):
    """Compare bonded triples with unrestricted geometric orientation probes.

    Project each augmented graph back onto the original hands. An auxiliary
    orientation is free, and is never counted as a new chemical descriptor.
    """
    requested = {h[0]: set(h) for h in hands}
    # At seven labels an edge requires one shared label. Components have
    # disjoint unions of supports. One new hand meeting m of those unions
    # merges exactly those m components. No other new edges are possible.
    blocks, _ = components(
        requested, lambda i, j: not requested[i].isdisjoint(requested[j])
    )
    owner = {
        x: k for k, block in enumerate(blocks) for i in block for x in requested[i]
    }
    first_extra = {}
    single = []
    nonflat = 0
    for i, row in enumerate(neighbors):
        if i in requested or len(row) < 3:
            continue
        for tips in combinations(sorted(row), 3):
            candidate = [i, *tips]
            det = volume(xyz, candidate)
            if not det:
                continue
            nonflat += 1
            first_extra.setdefault(i, candidate)
            touched = {owner[x] for x in candidate if x in owner}
            if len(touched) > 1:
                after = len(blocks) - len(touched) + 1
                single.append(dict(hand=candidate, determinant=det, components=after))

    def count(k, supports):
        # The full closed neighborhoods give a supergraph, even if one
        # tries every nonflat neighbor triple at every eligible center.
        groups, _ = components(
            supports, lambda i, j: len(supports[i] & supports[j]) >= 8 - k
        )
        return sum(not requested.keys().isdisjoint(g) for g in groups)

    extra = list(first_extra.values())
    augmented = dict(requested)
    augmented.update((h[0], set(h)) for h in extra)
    neighborhoods = {i: neighbors[i] | {i} for i in augmented}

    # A four-label probe meeting each of two supports in at least two
    # labels is visible together with each in a six-label restriction.
    # Join all original components to the first with a star of witnesses.
    groups, _ = components(
        requested, lambda i, j: len(requested[i] & requested[j]) >= 2
    )
    probes = []
    links = []
    for group in groups[1:]:
        a, b = groups[0][0], group[0]
        for hand in combinations(sorted(requested[a] | requested[b]), 4):
            if (
                len(requested[a].intersection(hand)) < 2
                or len(requested[b].intersection(hand)) < 2
            ):
                continue
            det = volume(xyz, hand)
            if det:
                links.append(dict(centers=[a, b], hand=hand, determinant=det))
                probes.append(hand)
                break
        else:
            raise ValueError(f"no six-label bridge between {a} and {b}")
    alternatives = [
        item["hand"] for item in single if item["hand"] != first_extra[item["hand"][0]]
    ]
    all_hands = hands + extra + probes + alternatives
    check_products(table, all_hands, [volume(xyz, h) for h in all_hands])
    return dict(
        collective_selection="first lexicographic nonflat triple per extra center",
        single_selection="every nonflat triple at every extra center",
        nonflat_extra_triples=nonflat,
        extra_bonded_hands=extra,
        single_bonded_improvements_at_7=single,
        bonded_components={k: count(k, augmented) for k in (6, 7)},
        full_neighborhood_lower_bound={k: count(k, neighborhoods) for k in (6, 7)},
        unrestricted_bridges_at_6=links,
    )


def audit(data):
    xyz, neighbors, sites = validate(data)
    n = len(xyz)
    table, rows, reads = recover(n, lambda i, j: squared(xyz[i], xyz[j]))
    pairs = 0
    for i, j in combinations(range(n), 2):
        if table[i][j] != squared(xyz[i], xyz[j]):
            raise ValueError(f"reconstruction mismatch at {(i, j)}")
        pairs += 1
    hands = [[i, *sorted(neighbors[i])[:3]] for i in sites]
    volumes = [volume(xyz, h) for h in hands]
    if 0 in volumes:
        raise ValueError(f"flat ordered hand at site {sites[volumes.index(0)]}")
    checked = check_products(table, hands, volumes)
    return dict(
        vertices=n,
        edges=len(data["edges"]),
        sites=len(sites),
        site_source="sites" if "sites" in data else "inferred degree >= 3",
        ordered_hands=hands,
        determinants=volumes,
        row_labels=rows,
        queried_unordered_pairs=reads,
        verified_unordered_pairs=pairs,
        checked_products_including_self=checked,
        auxiliary=auxiliary(xyz, neighbors, hands, table),
        **visibility(neighbors, sites, hands),
    )


def audit_path(path):
    raw = path.read_bytes()
    return dict(
        path=str(path), sha256=hashlib.sha256(raw).hexdigest(), **audit(json.loads(raw))
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path, nargs="+")
    args = parser.parse_args()
    samples = []
    for path in args.inputs:
        try:
            samples.append(audit_path(path))
        except (OSError, ValueError) as exc:
            parser.error(f"{path}: {exc}")
    print(
        json.dumps(
            dict(
                index_base=0,
                order="requested center then three lowest neighbor indices",
                coordinates="exact input integers",
                samples=samples,
            ),
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
