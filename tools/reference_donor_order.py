"""Rule 4b reference populations on matched, fully signed retained ligand trees."""

from collections import Counter, deque
from dataclasses import dataclass
from functools import cmp_to_key


def prefix_pair_word(top, children, prior_sign, classes, hands, ref):
    """Return fixed-reference bits and their occurrence IDs in hierarchical order."""
    order = {}
    like = {}

    def compare(a, b):
        queue = deque([(a, b)])
        while queue:
            x, y = queue.popleft()
            if like[x] != like[y]:
                return 1 if like[x] else -1
            queue.extend(zip(order[x], order[y], strict=True))
        return 0

    nodes = [top]
    for node in nodes:
        nodes.extend(children[node])
    for node in reversed(nodes):
        if classes[node] == 2 and node not in hands:
            return None
        like[node] = classes[node] == 2 and hands[node] == ref

        def compare_children(a, b, parent=node):
            return prior_sign(parent, a, b) or compare(a, b)

        order[node] = sorted(
            children[node], key=cmp_to_key(compare_children), reverse=True
        )
    lane = [top]
    for node in lane:
        lane.extend(order[node])
    return tuple(like[node] for node in lane), lane


@dataclass(frozen=True)
class ReferencePopulation:
    """Multiplicity of each hand in the selected class, at depth from the top."""

    depth: int
    r_count: int
    s_count: int

    @property
    def references(self):
        if self.r_count == self.s_count:
            return (True, False)
        return (self.r_count > self.s_count,)


def first_reference_population(top, children, ranks, hands):
    """Count donor occurrences at the first depth and greatest full rank prefix.

    State IDs may be shared when their hand, earlier rank and all onward slots
    are occurrence-invariant. In particular, arrivals with different hands at
    one atom need distinct states. Ranks are comparable across all parents,
    repeated slots are parallel edges, and hands are True (R) or False (S).
    An unsupported hand in the selected class leaves the population unresolved.

    Every prefix of a shortest donor path reaches its state at minimum depth:
    a shorter prefix could take the same suffix. Mark just the states on these
    shortest paths. Then, one depth at a time, take the highest viable child
    rank across all parents sharing the winning prefix. Add a parent's path
    count once per winning slot. No path or rank-word expansion is needed.

    For V reached states and E inspected slots, O(V+E) expected dictionary
    operations and O(V) auxiliary entries. Each addition costs O(B) bit
    operations for B-bit counts; a DAG path is identified by its subset of
    slots, so B is at most E+1 even for exponentially many occurrences.
    """
    layers = [{top}]
    seen = {top}
    while not any(node in hands for node in layers[-1]):
        following = {
            child for parent in layers[-1] for child in children[parent]
            if child not in seen
        }
        if not following:
            return None
        layers.append(following)
        seen.update(following)

    layers[-1] = {node for node in layers[-1] if node in hands}
    for i in range(len(layers) - 2, -1, -1):
        layers[i] = {
            parent for parent in layers[i]
            if any(child in layers[i + 1] for child in children[parent])
        }

    counts = {top: 1}
    for viable in layers[1:]:
        highest = None
        following = Counter()
        for parent, multiplicity in counts.items():
            for child in children[parent]:
                if child not in viable:
                    continue
                rank = ranks[child]
                if highest is None or rank > highest:
                    highest = rank
                    following.clear()
                if rank == highest:
                    following[child] += multiplicity
        counts = following
    r_count = s_count = 0
    for node, count in counts.items():
        if hands[node] is True:
            r_count += count
        elif hands[node] is False:
            s_count += count
        else:
            return None
    return ReferencePopulation(len(layers) - 1, r_count, s_count)


def _pooled_pair_word(top, children, ranks, hands, ref):
    """Pool nodes sharing the whole earlier constitutional path (Hanson Fig. 9).

    Inside each earlier path class use the full sequence of fixed-reference
    matches, highest first. Compress the equal match prefixes at each sphere.
    """
    groups = [[(top, 0)]]
    bits, lane = [], []
    while groups:
        following = []
        for group in groups:
            keyed = [((prefix, hands.get(node) == ref), node) for node, prefix in group]
            keyed.sort(key=lambda item: item[0], reverse=True)
            by_rank = {}
            previous, priority = None, len(group)
            for key, node in keyed:
                if key != previous:
                    priority -= 1
                    previous = key
                bits.append(key[1])
                lane.append(node)
                for child in children[node]:
                    by_rank.setdefault(ranks[child], []).append((child, priority))
            following.extend(by_rank[key] for key in sorted(by_rank, reverse=True))
        groups = following
    return tuple(bits), lane


def _difference(first, second, depths):
    bits, nodes = first
    for a, b, node in zip(bits, second[0], nodes, strict=True):
        if a != b:
            return 1 if a else -1, depths[node]
    return None


def _outcome_difference(words, depths):
    # Rank complete readings by outcome. Reflection exchanges R and S
    # readings and consequently preserves the sorted pair of readings.
    ordered = [
        sorted(readings.values(), key=lambda item: item[0], reverse=True)
        for readings in words
    ]
    for a, b in zip(*ordered, strict=True):
        choice = _difference(a, b, depths)
        if choice:
            return choice
    return None


def compare_reference_populations(
    tops, atoms, tree, real, marks, z, depths, ranks, hands
):
    """Certify a multiple-reference decision after checking the complete Rule 4a tie.

    All tags must already have strict Rule 1a hands at every real occurrence.
    Ambiguous earlier sibling ranks must have identical marked constitutional trees.
    """
    if any(type(hand) is not bool or not real[node] for node, hand in hands.items()):
        return None
    children = [ns[1:] for ns in tree]
    shapes = {}
    unsigned, signed, reflected = {}, {}, {}
    classes = [2 if node in hands else 0 for node in range(len(tree))]
    for top in tops:
        nodes = [top]
        for node in nodes:
            nodes.extend(children[node])
        for node in reversed(nodes):
            key = (z[atoms[node]], real[node], marks[node], classes[node])
            # Class-isomorphic tied siblings agree through Rule 4a at all depths.
            # A stricter earlier 4a ordering here would change both the population
            # and the subsequent traversal, so leave that case to another reader.
            tied = {}
            for child in children[node]:
                if tied.setdefault(ranks[child], unsigned[child]) != unsigned[child]:
                    return None
            for codes, invert in ((unsigned, None), (signed, False), (reflected, True)):
                bit = (
                    0
                    if invert is None or node not in hands
                    else 1 + (hands[node] ^ invert)
                )
                shape = (key, bit, tuple(sorted(codes[q] for q in children[node])))
                codes[node] = shapes.setdefault(shape, len(shapes))
    left, right = tops
    if unsigned[left] != unsigned[right]:
        return None

    populations = [first_reference_population(top, children, ranks, hands) for top in tops]
    if any(pop is None or pop.r_count + pop.s_count < 2 for pop in populations):
        return None
    references = [pop.references for pop in populations]
    sphere = depths[left] + populations[0].depth
    if len(references[0]) != len(references[1]):
        return "4b", 1 if len(references[0]) == 1 else -1, sphere
    if signed[left] == signed[right]:
        return "tie", 0, None

    def prior_sign(_parent, a, b):
        return (ranks[a] > ranks[b]) - (ranks[b] > ranks[a])

    words = []
    for top, refs in zip(tops, references, strict=True):
        readings = {
            ref: prefix_pair_word(top, children, prior_sign, classes, hands, ref)
            for ref in refs
        }
        words.append(readings)
    grouped_choice = _outcome_difference(words, depths)
    pooled = [
        {ref: _pooled_pair_word(top, children, ranks, hands, ref) for ref in refs}
        for top, refs in zip(tops, references, strict=True)
    ]
    if grouped_choice != _outcome_difference(pooled, depths):
        # Equal path ranks can span nonidentical signed parental subtrees.
        # A disagreement about the ordering is an explicit undecided result.
        return None, 0, None
    if grouped_choice:
        return "4b", *grouped_choice
    if signed[left] == reflected[right]:
        # Absolute R preference is evaluated in hierarchy order. Even with a
        # single majority reference a minority hand can occur in the leading
        # subbranch. P-92.6 Example 6 illustrates the absolute R comparison.
        for top, readings in zip(tops, words, strict=True):
            if True not in readings:
                readings[True] = prefix_pair_word(
                    top, children, prior_sign, classes, hands, True
                )
        choice = _difference(words[0][True], words[1][True], depths)
        if choice:
            return "5", *choice
    return None
