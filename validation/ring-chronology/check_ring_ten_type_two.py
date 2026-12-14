"""Six reading bits from a ten-row circuit with gauge columns 4,2,2,2.

Use the pair quotient and length tests of check_ring_ten_type_one.
The six input bits split into low z and high b of three bits each.
Four anchors give a tetrahedron at b=0. Three pairs are separated
by the low word 7 at b equal to the three unit vectors. Their three
pair sums differ by the three distinct nonzero gauges in a plane.
"""

import json
from collections import Counter
from itertools import product

from check_ring_ten_type_one import (
    Rows,
    candidates,
    finish,
    minimum_ten,
    reduced_lifts,
)

LOW = (0, 1, 2, 4)
HIGH = (8, 16, 32)
ANCHORS = LOW + tuple(
    row
    for gauge, point in enumerate(HIGH, start=1)
    for row in (point, point ^ 7 ^ (gauge << 6))
)
PATTERNS = ("0000", "0001", "0011", "0012", "0123")


def low_section(pattern: str) -> Rows:
    """The four missing low inputs must all have gauge in 4,5,6,7.

    For z in LOW, z+7 is the sum of the other three tetrahedron
    points (gauge zero), or z plus either endpoint pair (gauges 1,2,3).
    Those choices shorten the target. The tetrahedron may be permuted
    arbitrarily: its affine permutation Lz+c extends to Lz+c(1+sum b_i),
    because L fixes 7. On the external gauges, GL(2,2) on the gauge
    plane with corresponding high-axis permutation, and translations
    of the third gauge unit, act as all of S4. Only multiplicities matter.
    """
    return ANCHORS + tuple(
        z ^ 7 ^ ((4 + int(a)) << 6) for z, a in zip(LOW, pattern, strict=True)
    )


def allowed(rows: Rows) -> dict[int, Rows] | None:
    """Reject a partial table or return its remaining input domains."""
    extras = reduced_lifts(rows)
    if extras is None:
        return None
    options = candidates(rows, extras)
    if options is None or not minimum_ten(extras):
        return None
    return options


def permitted(options: dict[int, Rows]) -> set[int]:
    return {v for values in options.values() for v in values}


def faces(
    initial: Rows, options: dict[int, Rows], index: int
) -> list[tuple[Rows, set[int]]]:
    """Fill the six remaining points above the indicated high unit.

    Independently swap that pair of anchors by adding 7 b_i to z
    and (i+1) b_i to the gauge. The six low words 1,...,6 reverse
    order. This fixes every row on the other two singleton faces.
    """
    out = []
    domains = [options[HIGH[index] | j] for j in range(1, 7)]
    shift = 7 | ((index + 1) << 6)
    for face in product(*domains):
        if tuple(v ^ shift for v in reversed(face)) < face:
            continue
        rest = allowed(initial + face)
        if rest is not None:
            out.append((face, permitted(rest)))
    return out


def search(pattern: str, profiles: Counter[int], counts: Counter[str]) -> list[int]:
    """Join compatible faces, then fill the 32 other inputs."""
    initial = low_section(pattern)
    options = allowed(initial)
    if options is None:
        return []
    sections = [faces(initial, options, i) for i in range(3)]
    first, second, third = sorted(sections, key=len)
    for left, left_permits in first:
        for right, right_permits in second:
            if not left_permits.issuperset(right) or not right_permits.issuperset(left):
                continue
            counts["face_pairs"] += 1
            pair = left + right
            rest = allowed(initial + pair)
            if rest is None:
                continue
            counts["surviving_pairs"] += 1
            pair_permits = permitted(rest)
            for last, last_permits in third:
                if not pair_permits.issuperset(last) or not last_permits.issuperset(
                    pair
                ):
                    continue
                counts["face_triples"] += 1
                finish(initial + pair + last, profiles, counts, ANCHORS)
    return [len(group) for group in sections]


def main() -> None:
    """Report counts with the stated symmetry reductions."""
    profiles: Counter[int] = Counter()
    counts: Counter[str] = Counter()
    sizes = {pattern: search(pattern, profiles, counts) for pattern in PATTERNS}
    if profiles != {16: 150, 20: 52, 21: 42, 22: 18}:
        raise AssertionError(f"Unexpected prediction profiles: {profiles}")
    print(
        json.dumps(
            {
                "faces_by_low_pattern": sizes,
                "search": dict(sorted(counts.items())),
                "complete_charts": sum(profiles.values()),
                "charts_by_error_count": dict(sorted(profiles.items())),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
