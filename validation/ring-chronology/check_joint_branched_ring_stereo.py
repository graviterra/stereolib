"""Exhaustive small-ring joint descriptor checks against atom-renumbered RDKit graphs."""

from collections import Counter
from itertools import combinations, product
from random import Random

from check_partial_branched_ring_stereo import CF3, ET, ME, oracle
from joint_branched_ring_stereo import joint_descriptor_count
from partial_branched_ring_stereo import descriptor_counts
from rdkit import rdBase


def main():
    if not __debug__:
        raise RuntimeError("Run this verification with Python assertions enabled")
    rng = Random(20261209)
    alphabet = (None, "R", "S", "r", "s")
    checks = completions = 0
    for pairs in (
        [(1, 9)] * 3,
        [(1, 9)] * 4,
        [(1, 9)] * 5,
        [(1, ME), (1, 1), (9, CF3), (ET, ME), (CF3, 9), (1, 1)],
        [(1, 9), (ME, 17), (1, 1), (35, 53)],
    ):
        active, words = oracle(pairs, rng)
        completions += len(words)
        n = len(pairs)
        for partial in ([None] * n, [False if i in active[::2] else None for i in range(n)]):
            compatible = [word for hands, word in words.items()
                          if all(h is None or h == b for h, b in zip(partial, hands, strict=True))]
            for size in range(4):
                for sites in combinations(range(n), size):
                    expected = Counter(tuple(word[i] for i in sites) for word in compatible)
                    for target in product(alphabet, repeat=size):
                        query = dict(zip(sites, target, strict=True))
                        actual = joint_descriptor_count(pairs, partial, query)
                        assert actual == expected[target], (pairs, partial, query, actual, expected)
                        checks += 1
    pairs, partial = [(1, 9)] * 4, [None] * 4
    request = {0: "r", 1: "R", 2: "r"}
    for size, counts in enumerate(([16], [4, 4, 4], [1, 2, 1], [0])):
        assert [joint_descriptor_count(pairs, partial, {i: request[i] for i in sites})
                for sites in combinations(request, size)] == counts
    # Two antipodal active sites share the same pair of physical hands.
    n = 64
    pairs = [(1, 9) if i % (n // 2) == 0 else (1, 1) for i in range(n)]
    assert joint_descriptor_count(pairs, [None] * n, {0: "r", 32: "r"}) == 2
    assert joint_descriptor_count(pairs, [None] * n, {0: "r", 32: "s"}) == 0
    # A 65-hand example checks the full two-site mass without listing 2**65 inputs.
    n = 65
    pairs, hands = [(1, 9)] * n, [None] * n
    marginal = descriptor_counts(pairs, hands)[0]
    histogram = {(a, b): joint_descriptor_count(pairs, hands, {0: a, 1: b})
                 for a, b in product(alphabet, repeat=2)}
    assert sum(histogram.values()) == 2**65
    for a in alphabet:
        assert sum(histogram[a, b] for b in alphabet) == marginal[a]
        assert sum(histogram[b, a] for b in alphabet) == marginal[a]
    assert joint_descriptor_count(pairs, hands, {0: "R", 1: "S", 2: "r"}) == 1065320320
    print(f"RDKit {rdBase.rdkitVersion}: {checks} queried counts against "
          f"{completions} completed molecular graphs. Pairwise-compatible triple excluded.")


if __name__ == "__main__":
    main()
