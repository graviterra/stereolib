"""Check remote parity and both one-phase flips on six-label partitions.

Affine symmetry fixes the distinguished label at 0. The mate pairs are
01, 23, 45. Up to complement on the other five positions, a nonzero
remote functional uses one or two positions. The stabilizer swaps the
two remaining pairs and swaps within each, giving five cases below.
Survival is a necessary condition only. A flip can preserve a partition.
"""

import json
from collections import defaultdict
from collections.abc import Iterator

from check_ring_gauge_rectangles import bits, close_rectangle, setup

SIZE = 6
FULL = (1 << SIZE) - 1
PHASES, CUTS, ELIGIBLE, GRIDS = setup(SIZE)
WIDTH = len(PHASES)
UNIVERSE = (1 << WIDTH) - 1
EXPECTED = {2: (21759, 11095), 4: (440, 0), 6: (96, 0), 12: (6638, 76), 20: (364, 0)}


def partitions(forced: list[int], allowed: list[int]) -> Iterator[tuple[int, ...]]:
    """Enumerate all covers by branching on one unassigned phase at a time."""
    while True:
        free = UNIVERSE
        for cells in forced:
            if cells & ~free:
                return
            free ^= cells
        once = twice = thrice = 0
        grew = False
        for h, old in enumerate(forced):
            allowed[h] &= free | old
            if old:
                new, allowed[h] = close_rectangle(GRIDS[h], old, allowed[h])
                if new & ~allowed[h]:
                    return
                forced[h] = new
                grew |= new != old
            thrice |= twice & allowed[h]
            twice |= once & allowed[h]
            once |= allowed[h]
        if once != UNIVERSE:
            return
        single = free & ~twice
        if not grew and not single:
            break
        for h, choices in enumerate(allowed):
            forced[h] |= single & choices
    if not free:
        yield tuple(forced)
        return
    target = next(bits((free & ~thrice) or free))
    for h, choices in enumerate(allowed):
        if choices & target:
            more = forced.copy()
            more[h] |= target
            yield from partitions(more, allowed.copy())


def charge(p: int) -> int:
    """XOR the occupied labels of an even phase vector."""
    value = 0
    for bit in bits(p):
        value ^= bit.bit_length() - 1
    return value


def verify(covers: set[tuple[int, ...]]) -> None:
    """Check exact coverage and projected product sizes without propagation."""
    if len(covers) != 92571:
        raise AssertionError(f"Unexpected partition count: {len(covers)}")
    for cover in covers:
        used = 0
        for cells in cover:
            if used & cells:
                raise AssertionError("Overlapping rectangles")
            used |= cells
        if used != UNIVERSE:
            raise AssertionError("Incomplete partition")
    for h, cut in enumerate(CUTS):
        for cells in {cover[h] for cover in covers}:
            phases = [PHASES[b.bit_length() - 1] for b in bits(cells)]
            left = {p & cut for p in phases}
            right = {p & ~cut for p in phases}
            if any(x.bit_count() % 2 for x in left) or len(left) * len(right) != len(
                phases
            ):
                raise AssertionError("Invalid rectangle")


def remote_side(cut: int, label: int) -> int:
    """Return the side of this cut not containing label."""
    return FULL ^ cut if cut & (1 << label) else cut


def restrictions(label: int, d: int) -> tuple[list[int], int]:
    """Give odd phases per cut and the cells forbidden to repeat on a flip."""
    odd = []
    forbidden = 0
    for h, cut in enumerate(CUTS):
        remote = remote_side(cut, label)
        odd.append(
            sum(
                1 << t for t, p in enumerate(PHASES) if (p & remote & d).bit_count() % 2
            )
        )
        charges = {
            charge(q) for q in PHASES if not q & ~remote and (q & d).bit_count() % 2
        }
        for t, p in enumerate(PHASES):
            if 0 in charges or charge(p) in charges:
                forbidden |= 1 << (h * WIDTH + t)
    return odd, forbidden


def blocks(row: int) -> Iterator[int]:
    """Packed rows have one WIDTH-bit block per cut, one bit per phase."""
    for h in range(len(CUTS)):
        yield (row >> (h * WIDTH)) & UNIVERSE


def constant(row: int, odd: list[int]) -> bool:
    """Test that each used rectangle has constant remote parity."""
    return all(
        cells & mask in (0, cells) for cells, mask in zip(blocks(row), odd, strict=True)
    )


def projection(row: int, label: int) -> tuple[set[int], ...]:
    """Project each rectangle onto the side away from label."""
    return tuple(
        {PHASES[b.bit_length() - 1] & remote_side(cut, label) for b in bits(cells)}
        for cells, cut in zip(blocks(row), CUTS, strict=True)
    )


def fixed_point(
    rows: set[int], tests: list[tuple[int, int]], *, project: bool
) -> set[int]:
    """Require a neighbor for each label, mask and changed phase."""
    flips = []
    for label, forbidden in tests:
        views = {row: projection(row, label) for row in rows} if project else {}
        for r in (0, 1):
            changed = sum(
                1 << (h * WIDTH + t)
                for h in range(len(CUTS))
                for t, p in enumerate(PHASES)
                if (p >> label) & 1 == r
            )
            flips.append((changed, changed & forbidden, views))
    while True:
        before = len(rows)
        for changed, bad, views in flips:
            groups: dict[int, list[int]] = defaultdict(list)
            for row in rows:
                groups[row & ~changed].append(row)
            # Repeated cells must pass the charge test. Shared cuts in the
            # joint test use the same opposite words in both samples.
            rows = {
                row
                for group in groups.values()
                for row in group
                if any(
                    not (row & other & bad)
                    and (
                        not project
                        or all(
                            not x or not y or x == y
                            for x, y in zip(views[row], views[other], strict=True)
                        )
                    )
                    for other in group
                )
            }
        if len(rows) == before:
            return rows


def joint(rows: set[int]) -> list[dict[str, int]]:
    """Start with the 76 survivors at label 0 and mask 12."""
    _, first = restrictions(0, 12)
    results = []
    for label in range(SIZE):
        # Only a mate singleton or a whole remote pair survived individually.
        for d in (1 << (label ^ 1), 3, 12, 48):
            if d & (1 << label) or (label, d) == (0, 12):
                continue
            odd, second = restrictions(label, d)
            shared = {row for row in rows if constant(row, odd)}
            # Distinct masks at the same label can use different neighbors.
            tests = [(0, first), (label, second)]
            survivors = fixed_point(shared, tests, project=True)
            if survivors:
                raise AssertionError(f"Joint survivor at label {label}, mask {d}")
            results.append(
                {
                    "label": label,
                    "mask": d,
                    "constant": len(shared),
                    "fixed_point": len(survivors),
                }
            )
    return results


def main() -> None:
    """Verify counts even under python -O and emit a reproducible report."""
    covers = set(partitions([0] * len(CUTS), ELIGIBLE.copy()))
    verify(covers)
    rows = {
        sum(cells << (h * WIDTH) for h, cells in enumerate(cover)) for cover in covers
    }
    reports = []
    pairs = []
    for d, expected in EXPECTED.items():
        odd, forbidden = restrictions(0, d)
        initial = {row for row in rows if constant(row, odd)}
        final = fixed_point(initial, [(0, forbidden)], project=False)
        actual = len(initial), len(final)
        if actual != expected:
            raise AssertionError(f"Unexpected counts for {d}: {actual}")
        reports.append({"mask": d, "constant": len(initial), "fixed_point": len(final)})
        if d == 12:
            pairs = joint(final)
    if len(pairs) != 17:  # Two more masks at label 0, three at each other label.
        raise AssertionError("Incomplete joint tests")
    print(
        json.dumps(
            {"partitions": len(covers), "masks": reports, "joint_with_12": pairs},
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
