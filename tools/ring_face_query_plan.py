"""Exact adaptive pair-comparison plans for fixed indexed CIP words in uniform CHCl rings."""

import argparse
import json
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import inf

from chlorocycloalkane_recovery import _representative
from halocycloalkane_priority import assignments


def fibres(n):
    """Keep every indexed embedding, including embeddings of the same molecule."""
    groups = defaultdict(list)
    for h in product((False, True), repeat=n):
        word = "".join(x.descriptor or "-" for x in assignments((17,) * n, h))
        groups[word].append("".join("1" if x else "0" for x in h))
    return groups


def optimum(hands):
    """Return minimum worst-case depth and tree. Pair indices start at one."""
    if not hands:
        raise ValueError("Empty candidate set")
    n = len(hands[0])
    classes = {h: _representative(h) for h in hands}
    pairs = tuple(combinations(range(n), 2))

    @lru_cache(None)
    def solve(state):
        labels = sorted({classes[h] for h in state})
        if len(labels) == 1:
            return 0, {"configuration": labels[0]}
        best, tree = inf, {"indistinguishable": labels}
        for i, j in pairs:
            cis = tuple(h for h in state if h[i] == h[j])
            trans = tuple(h for h in state if h[i] != h[j])
            if not cis or not trans:
                continue
            a, left = solve(cis)
            b, right = solve(trans)
            depth = 1 + max(a, b)
            if depth < best:
                best, tree = depth, {"pair": [i+1, j+1], "cis": left, "trans": right}
        return best, tree

    return solve(tuple(hands))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--word", help="Indexed R/S/r/s sequence, '-' for a missing descriptor")
    args = parser.parse_args()
    if args.word is not None:
        if not 3 <= len(args.word) <= 10:
            parser.error("supported census covers 3 through 10 carbons")
        hands = fibres(len(args.word)).get(args.word)
        if not hands:
            parser.error("word does not occur")
        depth, tree = optimum(hands)
        print(json.dumps(dict(depth=depth if depth != inf else None, tree=tree,
                              indexed_hands=hands), indent=2))
    else:
        for n in range(3, 11):
            groups = fibres(n)
            depths = Counter(optimum(hands)[0] for hands in groups.values())
            print(n, len(groups), dict(sorted(depths.items())))


if __name__ == "__main__":
    main()
