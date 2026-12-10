"""Verify the exact adjacent-query optima on the unrestricted CHCl descriptor fibre."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from ring_cip_inverse_count import C, W, inverse
from ring_face_panel_48 import FIXED, adjacent_mask, decision_tree


def minimal_differences(masks):
    differences = {a ^ b for a, b in combinations(masks, 2)}
    assert 0 not in differences
    minimal = []
    for v in sorted(differences, key=lambda x: (x.bit_count(), x)):
        if not any((d & v) == d for d in minimal):
            minimal.append(v)
    return tuple(minimal)


def can_hit(edges, budget):
    """Exact hitting-set decision, branching on a necessary edge."""

    @lru_cache(None)
    def possible(todo, left):
        if not todo:
            return True
        # Pairwise disjoint masks require distinct observations.
        used = count = 0
        for mask in todo:
            if not (used & mask):
                used |= mask
                count += 1
        if count > left:
            return False
        choices = todo[0]
        while choices:
            bit = choices & -choices
            if possible(tuple(edge for edge in todo if not (edge & bit)), left - 1):
                return True
            choices ^= bit
        return False

    return possible(edges, budget)


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this verification")
    words, _ = inverse(W + C)
    assert len(words) == len(set(words)) == 1287
    tree = decision_tree(words)
    depths = Counter()
    for word in words:
        node, depth = tree, 0
        while not isinstance(node, str):
            index, trans, cis = node
            assert 1 <= index <= 48
            node = cis if word[index-1] == word[index % 48] else trans
            depth += 1
        assert node == word
        depths[depth] += 1
    assert max(depths) == (len(words) - 1).bit_length() == 11
    masks = list(map(adjacent_mask, words))
    chosen = sum(1 << (i-1) for i in FIXED)
    assert len({m & chosen for m in masks}) == len(words)
    constraints = minimal_differences(masks)
    assert len(constraints) == 62 and all(chosen & d for d in constraints)
    assert chosen.bit_count() == 15 and not can_hit(constraints, 14)
    print("C48 unrestricted fibre:", len(words), "configurations")
    print("Adaptive depth histogram:", dict(sorted(depths.items())))
    print("Optimal adjacent probes: 11 adaptive, 15 fixed. One fixed panel:", FIXED)


if __name__ == "__main__":
    main()
