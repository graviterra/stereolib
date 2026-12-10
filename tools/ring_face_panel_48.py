"""Generate or use a cis/trans decision tree for the entire indexed 48-carbon W+C fibre."""

import argparse
from functools import lru_cache
import json

from ring_cip_inverse_count import C, W, inverse

# One-based locants. Each is compared with the following carbon, wrapping at 48.
FIXED = (2, 3, 4, 5, 8, 9, 13, 31, 38, 39, 40, 42, 43, 46, 47)


def adjacent_mask(hand):
    """Bit i records a trans relationship at zero-based i and its successor."""
    return sum((v != hand[(i + 1) % len(hand)]) << i for i, v in enumerate(hand))


def decision_tree(words):
    """Find an adjacent-only tree at the information lower bound, if possible.

    Leaves contain exact numbered hands. An internal node is (one-based locant,
    trans child, cis child). Every input here must denote a distinct configuration.
    """
    n = len(words[0])
    masks = tuple(map(adjacent_mask, words))
    universe = (1 << len(words)) - 1
    if len(set(masks)) != len(words):
        raise ValueError("Adjacent relations do not distinguish these inputs")
    # Indistinguishable tests on the whole fibre need only one representative.
    columns = {sum(((v >> i) & 1) << k for k, v in enumerate(masks)): i for i in range(n)}

    @lru_cache(None)
    def search(state, depth):
        size = state.bit_count()
        if size == 1:
            return words[state.bit_length() - 1]
        if size > 1 << depth:
            return None
        choices = []
        for col, i in columns.items():
            positive = state & col
            count = positive.bit_count()
            big = max(count, size - count)
            if count and count < size and big <= 1 << (depth - 1):
                choices.append((big, i, positive))
        for _, i, positive in sorted(choices):
            yes = search(positive, depth - 1)
            if yes is not None:
                no = search(state ^ positive, depth - 1)
                if no is not None:
                    return i + 1, yes, no
        return None

    return search(universe, (len(words) - 1).bit_length())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--tree", action="store_true", help="print the complete tree as JSON")
    mode.add_argument("--answers", metavar="CT...", help="follow cis/trans answers and return the next question or hand")
    mode.add_argument("--fixed", metavar="CT...", help="decode 15 answers in the fixed published panel order")
    args = parser.parse_args()
    words, _ = inverse(W + C)
    if args.fixed is not None:
        answers = args.fixed.lower()
        if len(answers) != len(FIXED) or any(v not in "ct" for v in answers):
            parser.error("fixed panel requires exactly 15 c/t answers")
        matches = [h for h in words if "".join("t" if h[i-1] != h[i%48] else "c" for i in FIXED) == answers]
        if len(matches) > 1:
            raise RuntimeError("Fixed panel no longer separates the computed solutions")
        print(matches[0] if matches else "No compatible configuration")
        return
    tree = decision_tree(words)
    if tree is None:
        raise RuntimeError("Could not attain the predicted decision depth")
    if args.tree:
        print(json.dumps(tree, separators=(",", ":")))
        return
    node = tree
    for v in (args.answers or "").lower():
        if v not in "ct" or isinstance(node, str):
            parser.error("invalid answer string or too many observations")
        node = node[1 if v == "t" else 2]
    if isinstance(node, str):
        print(node)
    else:
        i = node[0]
        print(f"Are the chlorines at {i} and {i%48+1} cis or trans?")


if __name__ == "__main__":
    main()
