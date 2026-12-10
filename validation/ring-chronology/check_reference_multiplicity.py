"""Check ranked donor-path multiplicities against explicit small occurrence trees."""

import sys
from collections import defaultdict
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from reference_donor_order import (
    ReferencePopulation,
    compare_reference_populations,
    first_reference_population,
)


def expanded(top, children, ranks, hands):
    """Enumerate every path, including parallel slots, and compare whole words."""
    visits = [(top, ())]
    donors = defaultdict(list)
    for node, word in visits:
        if node in hands:
            donors[word].append(hands[node])
        visits.extend((child, (*word, ranks[child])) for child in children[node])
    if not donors:
        return None
    depth = min(map(len, donors))
    best = max(word for word in donors if len(word) == depth)
    values = donors[best]
    return ReferencePopulation(depth, values.count(True), values.count(False))


def grouped(top, children, ranks, hands):
    """Old selector: pool children of each tied parent group by descending rank."""
    groups = [[top]]
    depth = 0
    while groups:
        following = []
        for group in groups:
            donors = [hands[node] for node in group if node in hands]
            if donors:
                return ReferencePopulation(depth, donors.count(True), donors.count(False))
            by_rank = defaultdict(list)
            for parent in group:
                for child in children[parent]:
                    by_rank[ranks[child]].append(child)
            following.extend(by_rank[rank] for rank in sorted(by_rank, reverse=True))
        groups = following
        depth += 1
    return None


def differential(children, ranks, hands):
    count = first_reference_population(0, children, ranks, hands)
    expected = expanded(0, children, ranks, hands)
    assert count == expected == grouped(0, children, ranks, hands), (children, ranks, hands)
    return count


def small_dags():
    # A senior but donor-free branch, a lower-parent donor with a larger last
    # rank, and reconvergence at donor 5 along both winning and losing paths.
    children = [[1, 1, 2, 3], [4, 5, 5], [5, 6], [], [], [], []]
    ranks = [0, 2, 1, 3, 4, 4, 9]
    assert differential(children, ranks, {4: True, 5: False, 6: True}) == (
        ReferencePopulation(2, 2, 4)
    )
    assert differential(children, ranks, {2: False, 4: True}) == ReferencePopulation(1, 0, 1)
    assert differential(children, ranks, {0: True}) == ReferencePopulation(0, 1, 0)
    assert differential(children, ranks, {}) is None
    assert first_reference_population(0, children, ranks, {4: True, 5: "r"}) is None

    # Try every hand assignment, including absent, on a rejoining diamond.
    children = [[1, 1, 2], [3, 4], [3, 3], [4], []]
    for rank_bits in product(range(2), repeat=4):
        for values in product((None, False, True), repeat=4):
            hands = {i: hand for i, hand in enumerate(values, 1) if hand is not None}
            differential(children, (0, *rank_bits), hands)

    rng = Random(314159)
    for _ in range(1000):
        size = rng.randrange(2, 11)
        children = [
            [rng.randrange(i + 1, size) for _ in range(rng.randrange(5))]
            for i in range(size - 1)
        ] + [[]]
        ranks = [rng.randrange(3) for _ in children]
        hands = {i: rng.choice((True, False)) for i in range(size) if rng.randrange(4) == 0}
        differential(children, ranks, hands)


def exponential():
    depth = 512
    # Each layer has two distinct rank choices and two equivalent highest slots.
    # States share the next layer. At the final fork R:S is 2:1 or 1:1.
    children = [[] for _ in range(2 * depth + 3)]
    ranks = [0] * len(children)
    parents = [0]
    for i in range(depth):
        high, low = 2 * i + 1, 2 * i + 2
        ranks[high] = 1
        for parent in parents:
            children[parent] = [high, low, high]
        parents = [high, low]
    r, s = len(children) - 2, len(children) - 1
    for slots, r_weight, refs in (([r, s, r], 2, (True,)), ([s, r], 1, (True, False))):
        for parent in parents:
            children[parent] = slots
        actual = first_reference_population(0, children, ranks, {r: True, s: False})
        assert actual == ReferencePopulation(depth + 1, r_weight * 2**depth, 2**depth)
        assert actual.references == refs


def retained_occurrences():
    # Both ligand roots have two equivalent terminal donor occurrences. Give
    # every leaf the same physical atom ID, but retain each occurrence's hand.
    tree = [[1, 2], [0, 3, 4], [0, 5, 6], [1], [1], [2], [2]]
    depths = [0, 1, 1, 2, 2, 2, 2]
    for left, right, expected in (
        ((True, True), (True, False), ("4b", 1, 2)),
        ((False, True), (False, False), ("4b", -1, 2)),
        ((True, False), (False, True), ("tie", 0, None)),
        ((True, True), (False, False), ("5", 1, 2)),
    ):
        hands = dict(enumerate(left + right, start=3))
        for atoms in (list(range(7)), [0, 1, 2, 3, 3, 3, 3]):
            actual = compare_reference_populations(
                (1, 2), atoms, tree, [True] * 7, [0] * 7, [6] * 7,
                depths, [0] * 7, hands,
            )
            assert actual == expected, (actual, expected, atoms)


def deduplication_criterion():
    # Sorted positive weights suffice because every possible hand assignment
    # is tested. The sign includes zero, which selects two reference trials.
    from itertools import combinations_with_replacement

    for n in range(1, 8):
        for weights in combinations_with_replacement(range(1, 5), n):
            if n % 2:
                k = n // 2
                criterion = 2 * sum(weights[n - k:]) < sum(weights)
            else:
                criterion = weights[0] == weights[-1]
            agrees = True
            for signs in product((-1, 1), repeat=n):
                sites = sum(signs)
                votes = sum(a * b for a, b in zip(weights, signs, strict=True))
                if ((sites > 0) - (sites < 0)) != ((votes > 0) - (votes < 0)):
                    agrees = False
                    break
            assert agrees == criterion, weights


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    small_dags()
    exponential()
    retained_occurrences()
    deduplication_criterion()
    print("Ranked path counts agree on 2,300 small DAG cases, exponential slots and retained hand controls.")
