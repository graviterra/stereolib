"""Check bounds on singly attached twin components in the connected graph atlas.

The counted vertices are candidate cuts. Molecular stereogenicity can only
reduce their number. A binary vertex colour designates eligible sites.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations

import networkx as nx

TwinMaps = dict[int, list[tuple[int, tuple[dict[int, int], ...]]]]


def twin_maps(graph: nx.Graph) -> TwinMaps:
    """Record both directions of each root-preserving component isomorphism."""
    cuts = {}
    for site in nx.articulation_points(graph):
        reduced = graph.copy()
        reduced.remove_node(site)
        single = []
        for nodes in nx.connected_components(reduced):
            roots = nodes.intersection(graph[site])
            if len(roots) == 1:
                single.append((nodes, roots.pop()))
        for (left, a), (right, b) in combinations(single, 2):
            if len(left) != len(right):
                continue
            matcher = nx.isomorphism.GraphMatcher(
                graph.subgraph(left), graph.subgraph(right)
            )
            maps = tuple(
                mapping for mapping in matcher.isomorphisms_iter() if mapping[a] == b
            )
            if maps:
                reverse = tuple({v: u for u, v in mapping.items()} for mapping in maps)
                entries = cuts.setdefault(site, [])
                entries.append((sum(1 << i for i in left), maps))
                entries.append((sum(1 << i for i in right), reverse))
    return cuts


def coloured_sites(cuts: TwinMaps, colour: int) -> dict[int, int]:
    """Union the possible source components at each site for this colouring."""
    sites = {}
    for site, entries in cuts.items():
        sources = 0
        for component, maps in entries:
            if any(
                all(
                    ((colour >> u) & 1) == ((colour >> v) & 1)
                    for u, v in mapping.items()
                )
                for mapping in maps
            ):
                sources |= component
        if sources:
            sites[site] = sources
    return sites


def check_atlas() -> tuple[Counter, Counter]:
    graphs = Counter()
    cases = Counter()
    for graph in nx.graph_atlas_g():
        n = len(graph)
        if n == 0 or not nx.is_connected(graph):
            continue
        cycles = graph.number_of_edges() - n + 1
        graphs["total"] += 1
        graphs["polycyclic"] += cycles >= 2
        cuts = twin_maps(graph)
        for colour in range(1, 1 << n):
            sites = coloured_sites(cuts, colour)
            eligible = colour.bit_count()
            for s in graph:
                if not colour & (1 << s):
                    continue
                h = sum(bool(sources & (1 << s)) for sources in sites.values())
                assert 2**h <= eligible and 2 ** (h + 1) - 1 <= n, (
                    graph.edges,
                    colour,
                    s,
                    h,
                )
                cases[h] += 1
                if h and cycles >= 2:
                    cases["polycyclic positive"] += 1
                if h and eligible == 2**h:
                    cases["sharp eligible"] += 1
                if h and n == 2 ** (h + 1) - 1:
                    cases["sharp vertices"] += 1
    return graphs, cases


def check_polycyclic_witness() -> None:
    # 0,1 and 3,4 are the two pairs of terminal daughters. The other two
    # neighbours of fork 6 reconnect in a bicyclic diamond on vertices 7--10.
    graph = nx.Graph(
        [
            (0, 2),
            (1, 2),
            (2, 6),
            (3, 5),
            (4, 5),
            (5, 6),
            (6, 7),
            (6, 8),
            (7, 9),
            (7, 10),
            (8, 9),
            (8, 10),
            (9, 10),
        ]
    )
    colour = sum(1 << i for i in (0, 1, 3, 4))
    sites = coloured_sites(twin_maps(graph), colour)
    assert {site for site, sources in sites.items() if sources & 1} == {2, 6}
    assert graph.number_of_edges() - len(graph) + 1 == 3
    assert max(dict(graph.degree()).values()) == 4
    reduced = graph.copy()
    reduced.remove_node(6)
    assert nx.has_path(reduced, 7, 8)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    graphs, cases = check_atlas()
    assert graphs == {"total": 996, "polycyclic": 917}
    assert cases == {
        0: 399229,
        1: 6304,
        2: 16,
        "sharp eligible": 332,
        "sharp vertices": 20,
        "polycyclic positive": 2584,
    }
    check_polycyclic_witness()
    print(
        f"Connected graph atlas: {dict(graphs)}. Coloured, rooted cases: {dict(cases)}."
    )
    print(
        "Three-cycle witness: four eligible terminal sites, two nested candidate cuts."
    )
