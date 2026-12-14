"""Six reading bits from a ten-row circuit with gauge columns 1,3,3,3.

Rows are nine-bit words. The low six bits are the input, split into
three ordered two-spaces. The high three bits are the gauge. The ten
anchors are zero and the three nonzero points on each axis. Their three
axial sums (one per axis, including zero in each sum) have gauges 1,2,3.

Only equal binary pair sums and a minimum of ten for the formal target
are tested. The output records necessary prediction shapes for applying
the separate real sign argument. Counts refer to the stated ordering
and symmetry reductions, not to isomorphism classes.
"""

import json
from collections import Counter
from collections.abc import Iterator
from itertools import combinations, permutations, product

INPUTS = range(64)
AXES = (0, 1, 2)
NONZERO = (1, 2, 3)
PERMUTATIONS = tuple(permutations(range(3)))
ANCHORS = (0, 1, 2, 67, 4, 8, 140, 16, 32, 240)
ANCHOR_MASK = (1 << 10) - 1
ANCHOR_LIFTS = tuple(1 << i for i in range(10))
Face = tuple[int, ...]
Rows = tuple[int, ...]


def axial(axis: int, point: int) -> int:
    """Two axis units have gauge zero, their sum has gauge axis+1."""
    return (point << (2 * axis)) | ((axis + 1) << 6 if point == 3 else 0)


def face_rows(face: Face, first: int, second: int) -> Rows:
    """Restore a face from its gauge deviations from the two axial rows.

    In local coordinates the two axial sums have gauges 1,2. Of the
    eight deviations, 0,1,2 would express this row by three anchors
    in binary, and thus also in the pair quotient. Only 3 through 7
    remain. Map the first two gauge units to the indicated axial sums.
    """
    out = []
    for (a, b), value in zip(product(NONZERO, repeat=2), face, strict=True):
        gauge = value & 4
        if value & 1:
            gauge ^= first + 1
        if value & 2:
            gauge ^= second + 1
        out.append(axial(first, a) ^ axial(second, b) ^ (gauge << 6))
    return tuple(out)


def reduced_lifts(rows: Rows) -> Rows | None:
    """Keep ten anchor bits and quotient by all equal-pair relations.

    Compare every pair to one representative of its sum. A nonempty
    relation on just anchors would shorten the target by deleting
    those anchors. The extra bits in the resulting normal form are
    coordinates modulo the span of the anchors.
    """
    first = {}
    basis = {}
    for i, row in enumerate(rows):
        for j in range(i):
            direction = row ^ rows[j]
            formal = (1 << i) | (1 << j)
            if direction not in first:
                first[direction] = formal
                continue
            word = formal ^ first[direction]
            while word:
                if word <= ANCHOR_MASK:
                    return None
                pivot = word.bit_length() - 1
                if pivot not in basis:
                    basis[pivot] = word
                    break
                word ^= basis[pivot]

    pivots = sorted(basis, reverse=True)
    extras = []
    for i in range(10, len(rows)):
        word = 1 << i
        for pivot in pivots:
            if word & (1 << pivot):
                word ^= basis[pivot]
        # A new row in the anchor span either repeats an anchor
        # or replaces at least three of them by this one row.
        if word <= ANCHOR_MASK:
            return None
        # The same lower bound on replacement cost applies to a pair.
        for other in extras:
            gap = word ^ other
            if gap <= ANCHOR_MASK and gap.bit_count() > 2:
                return None
        extras.append(word)
    return tuple(extras)


def short_sums(extras: Rows, limit: int) -> Iterator[tuple[int, int]]:
    """Enumerate sums of extra rows with their least cost up to limit."""
    frontier = {0}
    seen = {0}
    yield 0, 0
    for cost in range(1, limit + 1):
        frontier = {v ^ x for v in frontier for x in extras} - seen
        if not frontier:
            return
        seen.update(frontier)
        for v in frontier:
            yield v, cost


def minimum_ten(extras: Rows) -> bool:
    """Two sums with equal extra bits combine to a sum on the anchors.

    Replacing more anchors than the cost gives a shortening. Conversely
    any shortening has at most eight extra rows, so it splits into
    two lists of at most four. The formal parity coordinate is preserved
    by all the relations.
    """
    groups: dict[int, list[tuple[int, int]]] = {}
    for v, cost in short_sums(extras, 4):
        low = v & ANCHOR_MASK
        bucket = groups.setdefault(v >> 10, [])
        for other, length in bucket:
            if (low ^ other).bit_count() > cost + length:
                return False
        bucket.append((low, cost))
    return True


def candidates(rows: Rows, extras: Rows) -> dict[int, Rows] | None:
    """A new row equal to a binary triple must lift to that triple.

    Use the proposed row and at most two other extra rows to try to
    replace more anchors than their cost. One such witness suffices
    to rule out the proposed row, regardless of later quotienting.
    """
    groups: dict[int, list[tuple[int, int]]] = {}
    for v, cost in short_sums(extras, 2):
        groups.setdefault(v >> 10, []).append((v & ANCHOR_MASK, cost))
    lifts = ANCHOR_LIFTS + extras
    forbidden = set()
    for i, j, k in combinations(range(len(rows)), 3):
        row = rows[i] ^ rows[j] ^ rows[k]
        if row in forbidden:
            continue
        lift = lifts[i] ^ lifts[j] ^ lifts[k]
        low = lift & ANCHOR_MASK
        for other, cost in groups.get(lift >> 10, ()):
            if (low ^ other).bit_count() > 1 + cost:
                forbidden.add(row)
                break

    used = {row & 63 for row in rows}
    out = {}
    for x in INPUTS:
        if x in used:
            continue
        options = tuple(v for g in range(8) if (v := x | (g << 6)) not in forbidden)
        if not options:
            return None
        out[x] = options
    return out


def normalize(face: Face) -> Face:
    """Add a combination of the first two gauge units to the third."""
    shift = next((u ^ 4 for u in face if u >= 4), 0)
    return tuple(u ^ shift if u >= 4 else u for u in face)


def face_orbit(face: Face) -> set[Face]:
    """Independent permutations of nonzero points on the two axes.

    These are linear changes in the two input spaces. After adjusting
    the gauges of the new basis rows by a linear function of the input,
    the deviations are merely permuted. Normalize the third gauge unit.
    """
    return {
        normalize(tuple(face[3 * i + j] for i in p for j in q))
        for p in PERMUTATIONS
        for q in PERMUTATIONS
    }


def faces() -> tuple[list[Face], list[Face], int]:
    """Test one representative per orbit and expand every survivor."""
    seen = set()
    representatives = []
    complete = set()
    tested = 0
    for face in product(range(3, 8), repeat=9):
        # Normalization makes the first entry other than 3 equal to 4.
        if next((u for u in face if u != 3), 4) != 4 or face in seen:
            continue
        orbit = face_orbit(face)
        seen.update(orbit)
        tested += 1
        extras = reduced_lifts(ANCHORS + face_rows(face, 0, 1))
        if extras is None or not minimum_ten(extras):
            continue
        representatives.append(face)
        for member in orbit:
            for shift in range(4):
                complete.add(tuple(u ^ shift if u >= 4 else u for u in member))
    if len(seen) != 1 + (5**9 - 1) // 4:
        raise AssertionError("Missing normalized face")
    return representatives, sorted(complete), tested


def sorted_columns(face: Face) -> bool:
    """Only the last axis is still freely permutable at the second face."""
    return face[0::3] <= face[1::3] <= face[2::3]


def prediction(rows: Rows, anchors: Rows = ANCHORS) -> int:
    """Certify one affine predictor using the modal derivative as a guess."""
    table = {v & 63: v >> 6 for v in rows}
    if len(table) != 64 or rows[:10] != anchors:
        raise AssertionError("Expected all inputs, with the anchors first")
    linear = [
        Counter(table[x] ^ table[x ^ u] for x in INPUTS).most_common(1)[0][0]
        for u in INPUTS
    ]
    if any(
        linear[x] ^ linear[1 << j] != linear[x ^ (1 << j)]
        for x in INPUTS
        for j in range(6)
    ):
        raise AssertionError("The proposed linear part is not additive")
    residual = [table[x] ^ linear[x] for x in INPUTS]
    offset = Counter(residual).most_common(1)[0][0]
    colors = [value ^ offset for value in residual]
    if Counter(colors[x & 63] for x in anchors) != Counter([0, 0, 0, *range(1, 8)]):
        raise AssertionError("Unexpected anchor multiplicities")
    errors = [x for x in INPUTS if colors[x]]
    annihilators = [
        a
        for a in INPUTS
        if all(((x ^ errors[0]) & a).bit_count() % 2 == 0 for x in errors)
    ]
    if len(errors) == 16:
        if len(annihilators) != 4:
            raise AssertionError("The 16 errors do not form an affine four-space")
    elif len(errors) not in (20, 21, 22) or len(annihilators) != 2:
        raise AssertionError(
            "Expected 10, 11 or 12 zeros on the exceptional hyperplane"
        )
    return len(errors)


def finish(
    rows: Rows, profiles: Counter[int], counts: Counter[str], anchors: Rows = ANCHORS
) -> None:
    """Test all remaining inputs, taking forced choices simultaneously."""
    counts["completion_nodes"] += 1
    extras = reduced_lifts(rows)
    if extras is None:
        return
    options = candidates(rows, extras) if len(rows) < 64 else {}
    if options is None or not minimum_ten(extras):
        return
    if not options:
        profiles[prediction(rows, anchors)] += 1
        return
    forced = tuple(values[0] for values in options.values() if len(values) == 1)
    if forced:
        finish(rows + forced, profiles, counts, anchors)
        return
    for row in min(options.values(), key=len):
        finish((*rows, row), profiles, counts, anchors)


def main() -> None:
    """Enumerate the three faces and then the remaining 27 inputs."""
    expected_anchors = (0, *(axial(i, a) for i in AXES for a in NONZERO))
    if ANCHORS != expected_anchors:
        raise AssertionError("Anchor encoding mismatch")
    first, all_faces, tested = faces()
    second = [face_rows(face, 0, 2) for face in all_faces if sorted_columns(face)]
    third = [face_rows(face, 1, 2) for face in all_faces]
    counts = Counter(
        face_orbits=tested,
        viable_face_orbits=len(first),
        viable_faces=len(all_faces),
        second_faces=len(second),
    )
    profiles: Counter[int] = Counter()
    for face in first:
        initial = ANCHORS + face_rows(face, 0, 1)
        for other in second:
            counts["face_pairs"] += 1
            rows = initial + other
            extras = reduced_lifts(rows)
            if extras is None:
                continue
            options = candidates(rows, extras)
            if options is None or not minimum_ten(extras):
                continue
            counts["surviving_pairs"] += 1
            permitted = {v for values in options.values() for v in values}
            for last in third:
                if permitted.issuperset(last):
                    counts["face_triples"] += 1
                    finish(rows + last, profiles, counts)

    expected = {16: 166, 20: 91, 21: 156, 22: 64}
    if profiles != expected:
        raise AssertionError(f"Unexpected prediction profiles: {profiles}")
    print(
        json.dumps(
            {
                "search": dict(sorted(counts.items())),
                "complete_charts": sum(profiles.values()),
                "charts_by_error_count": dict(sorted(profiles.items())),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
