"""Enumerate symmetries of the 22-carbon constitution, preserving bond orders."""
from itertools import product

import networkx as nx
from networkx.algorithms.isomorphism import GraphMatcher, categorical_edge_match


def skeleton(first_length, second_length):
    graph = nx.Graph()
    graph.add_edge(0, 1, order=2)
    left = []
    right = []
    start = 2
    for length in (first_length, second_length):
        bridge = list(range(start, start + length))
        nx.add_path(graph, [0, *bridge, 1], order=1)
        left.append(bridge[0])
        right.append(bridge[-1])
        start += length
    return graph, left, right


def induced_actions(graph, left, right):
    matcher = GraphMatcher(graph, graph, edge_match=categorical_edge_match("order", None))
    actions = []
    for mapping in matcher.isomorphisms_iter():
        reverse = mapping[0] == 1
        image_left, image_right = (right, left) if reverse else (left, right)
        actions.append((reverse, mapping[left[0]] == image_left[1], mapping[right[0]] == image_right[1]))
    return sorted(actions)


def main():
    graph, left, right = skeleton(10, 10)
    actions = induced_actions(graph, left, right)
    assert actions == sorted((reverse, swap, swap) for reverse, swap in product((False, True), repeat=2))
    print("22 carbons, four bond-order-preserving automorphisms")
    print("reverse axis / swap first carrier pair / swap second carrier pair")
    for action in actions:
        print(*(int(value) for value in action))
    print("0 of 4 invert bridge disposition; every implicit H permutation fixes that result")

    # Replacing either connected bridge by disconnected equal alkyl pendants
    # permits a one-end swap. This control cuts both paths at their midpoints.
    graph.remove_edges_from([(6, 7), (16, 17)])
    independent = induced_actions(graph, left, right)
    assert independent == list(product((False, True), repeat=3))
    print("After cutting both bridges: 4 of 8 symmetries invert the local pairing")


if __name__ == "__main__":
    main()
