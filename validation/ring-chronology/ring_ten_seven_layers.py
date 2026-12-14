"""Reading rank seven in a shortest ten, stage one.

A row has four low input bits x, two bits d, one bit z, and three
gauge bits.  The anchors are the sextet R in d=z=0 and the quartet D
at x=0, z=1.  Their common binary sum is the first gauge unit.

Generate one R-plane per surviving orbit.  For each plane, find possible
gauge functions above a single D anchor, measured relative to its gauge.
Each layer carries the low positions at which every other layer must
disagree.  All tests are necessary conditions.  They use the four-row
rule, shortest length ten and exclusion of reading rank at most six.
"""

import json
from collections import Counter
from collections.abc import Iterator
from itertools import combinations, permutations, product

from check_ring_ten_type_one import (
    ANCHOR_LIFTS,
    ANCHOR_MASK,
    Rows,
    minimum_ten,
    reduced_lifts,
    short_sums,
)

ANCHORS = (0, 1, 2, 4, 8, 143, 64, 80, 96, 240)
R_INDICES = (*range(6), *range(10, 20))
R_SUM = (1 << 6) - 1
POSITIONS = range(1, 16)
TRIPLES = tuple(1 | (1 << i) | (1 << j) for i, j in combinations(range(1, 6), 2))
TRIPLE_ROWS = tuple(ANCHORS[i] ^ ANCHORS[j] for i, j in combinations(range(1, 6), 2))
Layer = tuple[Rows, int]


def candidates(rows: Rows, extras: Rows) -> dict[int, Rows] | None:
    """Seven-input-bit version of the type-one triple test.

    If a proposed row is the binary sum of three assigned rows, it must
    lift to that triple.  Test whether that lift and at most two extra
    rows replace more anchors than they cost.  Future identifications of
    lift coordinates cannot remove such a shortening.
    """
    used = {row & 127 for row in rows}
    if len(used) == 128:
        return {}
    groups: dict[int, list[tuple[int, int]]] = {}
    for v, cost in short_sums(extras, 2):
        groups.setdefault(v >> 10, []).append((v & ANCHOR_MASK, cost))
    lifts = ANCHOR_LIFTS + extras
    forbidden = set()
    excluded = [0] * 128
    bad: dict[int, bool] = {}
    for i, j, k in combinations(range(len(rows)), 3):
        row = rows[i] ^ rows[j] ^ rows[k]
        x = row & 127
        if x in used or row in forbidden:
            continue
        lift = lifts[i] ^ lifts[j] ^ lifts[k]
        if lift not in bad:
            low = lift & ANCHOR_MASK
            bad[lift] = any(
                (low ^ other).bit_count() > 1 + cost
                for other, cost in groups.get(lift >> 10, ())
            )
        if bad[lift]:
            forbidden.add(row)
            excluded[x] += 1
            if excluded[x] == 8:
                return None

    out = {}
    for x in range(128):
        if x in used:
            continue
        options = tuple(v for g in range(8) if (v := x | (g << 7)) not in forbidden)
        out[x] = options
    return out


def _triple_actions() -> Iterator[tuple[tuple[int, int], ...]]:
    """S6 acting on the ten complementary triple pairs of R.

    Use the triple containing vertex zero.  Passing to its complement
    adds the binary gauge sum of R, namely one.
    """
    for perm in permutations(range(6)):
        action = []
        for i, j in combinations(range(1, 6), 2):
            mask = (1 << perm[0]) | (1 << perm[i]) | (1 << perm[j])
            flip = int(not mask & 1)
            action.append((TRIPLES.index(mask ^ (R_SUM if flip else 0)), flip))
        yield tuple(action)


def _colors(word: Rows) -> Rows:
    """Normalize a permutation of the three nonzero colors modulo one."""
    names: dict[int, int] = {}
    return tuple(names.setdefault(x, len(names)) for x in word)


def _signed_colors(word: Rows) -> Rows:
    """Normalize by all gauge automorphisms fixing one.

    They permute colors arbitrarily and flip the low bit on an even
    subset of colors.  The flips for the first two colors may be chosen
    independently.  They determine the third.
    """
    colors = _colors(tuple(x >> 1 for x in word))
    first = word[0] & 1
    second = word[colors.index(1)] & 1 if 1 in colors else 0
    flips = (first, second, first ^ second)
    return tuple(
        2 * (color + 1) + ((x & 1) ^ flips[color])
        for color, x in zip(colors, word, strict=True)
    )


def bases() -> Iterator[Rows]:
    """Yield twenty rows with the ten anchors first, in fixed order.

    Each nonanchor is specified by its gauge deviation from one triple.
    Deviations zero and one would replace a triple or its complement by
    a single row.  First quotient the three colors by S6 and relabeling.
    Then enumerate the remaining low bits and deduplicate the survivors
    under the full signed action.  The first two colors use up the two
    independent low-bit flips on their first occurrences.
    """
    actions = tuple(_triple_actions())
    seen_colors = set()
    seen_signed = set()
    for tail in product(range(3), repeat=9):
        word = (0, *tail)
        if word != _colors(word) or word in seen_colors:
            continue
        for action in actions:
            seen_colors.add(_colors(tuple(word[i] for i, _ in action)))
        free = [j for j in range(1, 10) if 1 not in word or j != word.index(1)]
        for bits in range(1 << len(free)):
            deviations = [2 * (color + 1) for color in word]
            for bit, index in enumerate(free):
                deviations[index] ^= (bits >> bit) & 1
            base = ANCHORS + tuple(
                row ^ (g << 7) for row, g in zip(TRIPLE_ROWS, deviations, strict=True)
            )
            extras = reduced_lifts(base)
            if extras is None or not minimum_ten(extras):
                continue
            if candidates(base, extras) is None:
                continue
            key = min(
                _signed_colors(tuple(deviations[i] ^ flip for i, flip in action))
                for action in actions
            )
            if key not in seen_signed:
                seen_signed.add(key)
                yield base


def rebases(base: Rows) -> Iterator[Rows]:
    """Yield R-plane sextets forced to have the original lifted R sum.

    Subsets and their entries are ordered by index in the twenty rows.
    Each such sextet can replace R, with the D quartet unchanged.
    """
    extras = reduced_lifts(base)
    if extras is None or len(base) != 20 or base[:10] != ANCHORS:
        raise ValueError("Expected a viable twenty-row base")
    lifts = ANCHOR_LIFTS + extras
    for i, j, k, a, b, c in combinations(R_INDICES, 6):
        if lifts[i] ^ lifts[j] ^ lifts[k] ^ lifts[a] ^ lifts[b] ^ lifts[c] == R_SUM:
            yield base[i], base[j], base[k], base[a], base[b], base[c]


class _MatchingTests:
    """Combine all forced R sextets in the original low coordinates.

    For x,y in 1..15, the mixed pair realizes the R edge of low
    direction u=x xor y if its gauge difference equals that edge's.
    Its representative at x has R coefficients given by edge x.  It must
    split edge u, meaning their intersection has odd size.  Any disjoint
    edge it splits gives an arrow from u to that edge.

    On a matching, a shortest directed cycle gives simultaneous pair
    replacements dropping reading rank.  R has only six vertices, so
    two-cycles and three-cycles suffice.  Arrows in different rebases
    have distinct bits.  Marks use the common low-coordinate positions.
    """

    def __init__(self, base: Rows) -> None:
        self.forbidden = {(x, y): 0 for x, y in combinations(POSITIONS, 2)}
        self.arrows = {pair: [0] * 8 for pair in self.forbidden}
        self.marks = {pair: [0] * 8 for pair in self.forbidden}
        self.cycles: list[int] = []
        for index, sextet in enumerate(rebases(base)):
            self._add(sextet, index * 256)

    def _add(self, sextet: Rows, offset: int) -> None:
        edge = {}
        gauge = {}
        for i, j in combinations(range(6), 2):
            delta = sextet[i] ^ sextet[j]
            edge[delta & 15] = (1 << i) | (1 << j)
            gauge[delta & 15] = delta >> 7
        if set(edge) != set(POSITIONS):
            raise AssertionError("A rebase lacks the fifteen distinct low edges")
        direction = {mask: u for u, mask in edge.items()}
        split = {
            u: sum(
                1 << (x - 1) for x in POSITIONS if (edge[x] & edge[u]).bit_count() == 1
            )
            for u in POSITIONS
        }

        def arrow(u: int, v: int) -> int:
            return 1 << (offset + 16 * u + v)

        for u, v in combinations(POSITIONS, 2):
            if edge[u] & edge[v]:
                continue
            self.cycles.append(arrow(u, v) | arrow(v, u))
            w = direction[R_SUM ^ edge[u] ^ edge[v]]
            if v < w:
                self.cycles.append(arrow(u, v) | arrow(v, w) | arrow(w, u))
                self.cycles.append(arrow(u, w) | arrow(w, v) | arrow(v, u))

        for x, y in self.forbidden:
            u = x ^ y
            g = gauge[u]
            if not split[u] & (1 << (x - 1)):
                self.forbidden[x, y] |= 1 << g
                continue
            # For every w splitting u, agreement with another layer at w
            # would realize the D pair and give the reverse arrow to u.
            self.marks[x, y][g] |= split[u]
            for v in POSITIONS:
                if not edge[u] & edge[v] and split[v] & (1 << (x - 1)):
                    self.arrows[x, y][g] |= arrow(u, v)

    def strong_marks(self, f: Rows) -> int | None:
        """Return a 15-bit mask, or reject an R-matching cycle."""
        arrows = 0
        marks = 0
        for (x, y), bits in self.arrows.items():
            g = f[x - 1] ^ f[y - 1]
            arrows |= bits[g]
            marks |= self.marks[x, y][g]
        if any(arrows & cycle == cycle for cycle in self.cycles):
            return None
        return marks


def _assignments(base: Rows, extras: Rows, tests: _MatchingTests) -> Iterator[Rows]:
    """Enumerate a single layer with early pair-equation elimination.

    Use D_0 at x=0 as the mixed origin.  Only internal differences
    enter here, so the other fifteen mixed points receive independent
    bits relative to this origin.  Every repeat of a binary difference
    forces an equation.  Eliminate the mixed bits first.  A relation
    left entirely on the base may be zero in the actual lift.  Reject
    only if the span of these relations supplies a shortening of e on
    the twenty base rows.  Full tests are applied again at the leaves.
    """
    options = candidates(base, extras)
    if options is None:
        return
    domains = {x: sum(1 << (row >> 7) for row in options[64 + x]) for x in POSITIONS}
    # allowed[x,y][g] lists possible gauges at y when x has gauge g.
    allowed = {}
    for (x, y), blocked in tests.forbidden.items():
        allowed[x, y] = allowed[y, x] = tuple(
            sum(1 << (g ^ d) for d in range(8) if not blocked & (1 << d))
            for g in range(8)
        )

    lifts = ANCHOR_LIFTS + extras
    first: dict[int, int] = {}
    for i, j in combinations(R_INDICES, 2):
        first[base[i] ^ base[j]] = lifts[i] ^ lifts[j]
    sums: dict[int, list[tuple[int, int]]] = {}
    for word, cost in short_sums(extras, 8):
        sums.setdefault(word >> 10, []).append((word & ANCHOR_MASK, cost))

    def short(relation: int) -> bool:
        # If relation vanishes, e + relation is another target word.
        low = (relation ^ ANCHOR_MASK) & ANCHOR_MASK
        return any(
            (low ^ other).bit_count() + cost <= 8
            for other, cost in sums.get(relation >> 10, ())
        )

    prior = [(0, 0)]

    def extend(
        row: int,
        bit: int,
        pivots: dict[int, int],
        relations: set[int],
    ) -> tuple[dict[int, int], set[int]] | None:
        basis = pivots.copy()
        for point, lift in prior:
            delta = row ^ point
            if delta not in first:
                continue
            word = bit ^ lift ^ first[delta]
            while word:
                pivot = word.bit_length() - 1
                if pivot < 20:
                    if word not in relations:
                        new = {word ^ v for v in relations}
                        if any(short(v) for v in new):
                            return None
                        relations = relations | new
                    break
                if pivot not in basis:
                    basis[pivot] = word
                    break
                word ^= basis[pivot]
        return basis, relations

    def search(
        remaining: dict[int, int], pivots: dict[int, int], relations: set[int]
    ) -> Iterator[Rows]:
        if not remaining:
            values = [0] * 15
            for row, _ in prior[1:]:
                values[(row & 15) - 1] = row >> 7
            yield tuple(values)
            return
        x = min(remaining, key=lambda i: remaining[i].bit_count())
        bit = 1 << (19 + len(prior))
        for g in range(8):
            if not remaining[x] & (1 << g):
                continue
            row = x | (g << 7)
            extended = extend(row, bit, pivots, relations)
            if extended is None:
                continue
            rest = {
                y: mask & allowed[x, y][g] for y, mask in remaining.items() if y != x
            }
            if not all(rest.values()):
                continue
            added = []
            for point, lift in prior:
                delta = row ^ point
                if delta not in first:
                    first[delta] = bit ^ lift
                    added.append(delta)
            prior.append((row, bit))
            yield from search(rest, *extended)
            prior.pop()
            for delta in added:
                del first[delta]

    yield from search(domains, {}, {0})


def _hyperplanes(point: int) -> int:
    """Mask of all hyperplanes of the five-flat containing D_0 and point.

    The five bits here encode x and z.  Translate D_0=(0,1) to zero.
    No inference is made from two rows merely sharing their low word.
    """
    return sum(1 << k for k in range(1, 32) if not ((point ^ 16) & k).bit_count() % 2)


HYPERPLANES = tuple(_hyperplanes(x) for x in range(32))


def _rank_drop(rows: Rows, extras: Rows) -> bool:
    """Look for an R replacement in a hyperplane through D_0.

    Such a sextet and the D quartet have reading rank at most 4+2.
    Two overlapping triples would already give a shortening.  Group
    triple sums by lift, storing the union of all hyperplane masks.
    """
    lifts = ANCHOR_LIFTS + extras
    points = [
        (lifts[i], HYPERPLANES[(row & 15) | ((row & 64) >> 2)])
        for i, row in enumerate(rows)
        if not row & 48
    ]
    seen: dict[int, int] = {}
    for (a, e), (b, f), (c, g) in combinations(points, 3):
        word = a ^ b ^ c
        planes = e & f & g
        if seen.get(word ^ R_SUM, 0) & planes:
            return True
        seen[word] = seen.get(word, 0) | planes
    return False


def layers(base: Rows) -> list[Layer]:
    """Return sorted (gauges at x=1..15, strong mark mask) pairs.

    Each layer is measured relative to its D anchor.  All permutations
    of D extend to affine symmetries preserving R after the affine
    prediction is renormalized.  It suffices to search over D_0.
    """
    extras = reduced_lifts(base)
    if extras is None:
        return []
    tests = _MatchingTests(base)
    out = []
    for f in _assignments(base, extras, tests):
        marks = tests.strong_marks(f)
        if marks is None:
            continue
        rows = base + tuple(64 + x + (g << 7) for x, g in enumerate(f, 1))
        full = reduced_lifts(rows)
        if full is None or _rank_drop(rows, full):
            continue
        if candidates(rows, full) is None or not minimum_ten(full):
            continue
        out.append((f, marks))
    return sorted(out)


def main() -> None:
    """Report stage-one counts in base order."""
    counts: Counter[str] = Counter()
    sizes = []
    for base in bases():
        counts["bases"] += 1
        counts["rebases"] += sum(1 for _ in rebases(base))
        choices = layers(base)
        sizes.append(len(choices))
        counts["layers"] += len(choices)
        counts["unmarked"] += sum(not marks for _, marks in choices)
    expected = {"bases": 62, "rebases": 880, "layers": 5868, "unmarked": 186}
    if counts != expected:
        raise AssertionError(f"Unexpected stage-one counts: {counts}")
    print(json.dumps({"counts": dict(counts), "layer_sizes": sizes}, indent=2))


if __name__ == "__main__":
    main()
