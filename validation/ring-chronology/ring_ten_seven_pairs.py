"""Join two or four mixed layers over a fixed rank-seven base.

The compatibility graph allows loops. A change of anchor sextet, or
replacing a plane pair at an agreeing input, preserves realizability.
Test representatives only after taking closure under these moves.
"""

from collections import Counter
from collections.abc import Iterable, Iterator
from itertools import combinations, permutations

from check_ring_ten_type_one import ANCHOR_LIFTS, minimum_ten, reduced_lifts
from ring_ten_seven_layers import Rows, candidates, rebases

Layer = tuple[int, ...]  # normalized gauges at low inputs 1,...,15
Node = tuple[int, ...]  # sorted indices of two or four layers, repeats allowed
AXES = (1, 2, 4, 8)
TRIPLES = tuple(combinations(range(1, 6), 2))
GAUGE_MAPS = tuple(
    tuple((i & 1) ^ (a if i & 2 else 0) ^ (b if i & 4 else 0) for i in range(8))
    for a in range(2, 8)
    for b in range(2, 8)
    if a >> 1 != b >> 1
)


def linear(layer: Layer) -> bool:
    f = (0, *layer)
    return all(f[u ^ x] == f[u] ^ f[x] for u in AXES for x in range(16))


def adjacency(marked: list[tuple[Layer, int]]) -> list[int]:
    """Common gauges are forbidden on marked inputs of either layer.

    A difference of 1 realizes the complementary plane pair, causing
    rank loss. Two copies of a linear layer are excluded by the
    parallel-layer proposition.
    """
    index = [[0] * 8 for _ in range(15)]
    private = [[0] * 8 for _ in range(15)]
    for i, (f, marks) in enumerate(marked):
        for j, value in enumerate(f):
            index[j][value] |= 1 << i
            if marks >> j & 1:
                private[j][value] |= 1 << i
    graph = []
    for i, (f, marks) in enumerate(marked):
        neighbors = (1 << len(marked)) - 1
        for j, value in enumerate(f):
            neighbors &= ~index[j][value ^ 1]
            neighbors &= ~(index[j][value] if marks >> j & 1 else private[j][value])
        if linear(f):
            neighbors &= ~(1 << i)
        graph.append(neighbors)
    return graph


def cliques(graph: list[int], size: int) -> Iterator[Node]:
    """Nondecreasing lists, allowing repetition only on a loop."""

    def visit(indices: Node, remaining: int) -> Iterator[Node]:
        if len(indices) == size:
            yield indices
            return
        while remaining:
            first = remaining & -remaining
            i = first.bit_length() - 1
            yield from visit((*indices, i), remaining & graph[i])
            remaining ^= first

    yield from visit((), (1 << len(graph)) - 1)


def base_actions(base: Rows) -> Iterator[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Find affine symmetries taking the anchors to forced sextets.

    Match the ten triple deviations under a gauge isomorphism fixing
    1. The affine map on the low four-space is determined by the
    image of the ordered sextet. Its linear part acts on mixed layers.
    """
    plane = {v & 15: v for v in base if not v & 112}

    def deviations(six: Rows) -> tuple[int, ...]:
        out = []
        for i, j in TRIPLES:
            triple = six[0] ^ six[i] ^ six[j]
            out.append((triple ^ plane[triple & 15]) >> 7)
        return tuple(out)

    source = deviations(base[:6])
    matching: dict[tuple[int, ...], list[tuple[int, ...]]] = {}
    for p in GAUGE_MAPS:
        matching.setdefault(tuple(p[x] for x in source), []).append(p)
    seen = set()
    for six in rebases(base):
        for target in permutations(six):
            for p in matching.get(deviations(target), ()):
                # The first five source masks are 0 and the low units.
                action = [0]
                for x in range(1, 16):
                    bit = x & -x
                    action.append(
                        action[x ^ bit] ^ target[0] ^ target[bit.bit_length()]
                    )
                for v in plane.values():
                    image = target[0] ^ action[v & 15] ^ (p[v >> 7] << 7)
                    if plane.get(image & 15) != image:
                        raise AssertionError("Action does not preserve the base")
                if len({v & 15 for v in action}) != 16:
                    raise AssertionError("Singular coordinate map")
                key = (tuple(action), p)
                if key not in seen:
                    seen.add(key)
                    yield key


def generators(base: Rows) -> Iterator[tuple[tuple[int, ...], tuple[int, ...]]]:
    """Select a small generating set by explicit permutation closure.

    A transformation permutes 128 low-word/gauge pairs. Omission of
    any symmetry would at worst make the search less efficient.
    """
    subgroup = {bytes(range(128))}
    moves = []
    for action, p in base_actions(base):
        permutation = bytes((v & 15) | (((v >> 7) ^ g) << 4) for g in p for v in action)
        if permutation in subgroup:
            continue
        yield action, p
        # Extend to a 256-entry table for bytes.translate.
        moves.append(permutation + bytes(range(128, 256)))
        queue = list(subgroup)
        for old in queue:
            for new in moves:
                result = old.translate(new)
                if result not in subgroup:
                    subgroup.add(result)
                    queue.append(result)


def pack(base: Rows, layers: list[Layer], node: Node) -> Rows:
    """Put the selected layers in ascending plane order."""
    return base + tuple(
        64 | (d << 4) | x | ((g ^ int(d == 3)) << 7)
        for d, idx in enumerate(node)
        for x, g in enumerate(layers[idx], start=1)
    )


class Moves:
    """Maps to -1 represent missing necessary candidates."""

    def __init__(self, base: Rows, layers: list[Layer]) -> None:
        self.layers = layers
        lookup = {f: i for i, f in enumerate(layers)}
        if len(lookup) != len(layers):
            raise AssertionError("Duplicate layer")
        self.actions = []
        for action, p in generators(base):
            images = []
            for f in layers:
                transformed = [0] * 16
                for v, g in zip(action[1:], f, strict=True):
                    transformed[v & 15] = (v >> 7) ^ p[g]
                images.append(lookup.get(tuple(transformed[1:]), -1))
            self.actions.append(images)

        self.shifts = []
        for layer in layers:
            f = (0, *layer)
            self.shifts.append(
                [
                    lookup.get(tuple(f[x ^ u] ^ f[u] for x in range(1, 16)), -1)
                    for u in range(1, 16)
                ]
            )

    def neighbors(self, node: Node) -> Iterator[Node]:
        for image in self.actions:
            yield tuple(sorted(image[i] for i in node))
        for a, b in combinations(range(len(node)), 2):
            i, j = node[a], node[b]
            for k, value in enumerate(self.layers[i]):
                if value == self.layers[j][k]:
                    w = list(node)
                    w[a], w[b] = self.shifts[i][k], self.shifts[j][k]
                    yield tuple(sorted(w))

    def components(self, nodes: Iterable[Node]) -> Iterator[list[Node]]:
        """Only use components closed under every necessary move.

        Each full-space move has finite order or is an involution.
        Hence the forward orbit of a realizable node is closed, and
        if one member is realizable then all are. A missing member
        rejects the whole orbit. Traverse all present neighbors even
        after detecting a missing one.
        """
        left = set(nodes)
        while left:
            start = left.pop()
            component = [start]
            seen = {start}
            closed = True
            for node in component:
                for other in self.neighbors(node):
                    if other in seen:
                        continue
                    if other not in left:
                        closed = False
                        continue
                    left.remove(other)
                    seen.add(other)
                    component.append(other)
            if closed:
                yield component


def admissible_pair(rows: Rows) -> bool:
    """Two layers and R have reading rank at most six.

    A four-row sum there equalling the D sum would yield a rank
    drop after adjoining the six R anchors. A four-row R replacement
    would instead shorten the ten directly.
    """
    extras = reduced_lifts(rows)
    if extras is None:
        return False
    reduced = ANCHOR_LIFTS + extras
    part = reduced[:8] + reduced[10:]  # exclude D_2 and D_3
    pairs = {x ^ y for x, y in combinations(part, 2)}
    if any(x ^ 960 in pairs or x ^ 63 in pairs for x in pairs):
        return False
    return candidates(rows, extras) is not None and minimum_ten(extras)


def joined(
    base: Rows, marked: list[tuple[Layer, int]], counts: Counter[str]
) -> Iterator[Rows]:
    """Test one representative per closed component, restoring all good pairs."""
    layers = [f for f, _ in marked]
    graph = adjacency(marked)
    if next(cliques(graph, 4), None) is None:
        return
    moves = Moves(base, layers)
    accepted = [0] * len(graph)
    for component in moves.components(cliques(graph, 2)):
        counts["pair_components"] += 1
        if admissible_pair(pack(base, layers, min(component))):
            counts["accepted_pair_components"] += 1
            counts["accepted_pairs"] += len(component)
            for i, j in component:
                accepted[i] |= 1 << j
                accepted[j] |= 1 << i
    for component in moves.components(cliques(accepted, 4)):
        counts["four_layer_components"] += 1
        counts["four_layer_tuples"] += len(component)
        rows = pack(base, layers, min(component))
        extras = reduced_lifts(rows)
        if (
            extras is not None
            and candidates(rows, extras) is not None
            and minimum_ten(extras)
        ):
            counts["joined"] += 1
            yield rows
