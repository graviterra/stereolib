"""Exact rectangle partitions for one active sign at excess three.

Choose one endpoint word per phase at each occupied label. The words of
even total phase have to be partitioned by the seven nonzero reversals.
For reversal h, eligibility requires even phase on the side i(h)=1,
and its assigned set must be a rectangle across this cut. The eight
label case allows all rectangles. Seven labels must force a full one.
Six labels provide a positive control with no full rectangle.
"""

import json


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def setup(size):
    # For seven labels the missing nonzero label can be sent to 7 by a
    # basis change fixing 0. For six we test just one positive example.
    full = (1 << size) - 1
    phases = [p for p in range(full + 1) if p.bit_count() % 2 == 0]
    cuts = [
        sum(1 << i for i in range(size) if (i & h).bit_count() % 2) for h in range(1, 8)
    ]
    eligible = []
    grids = []
    for cut in cuts:
        cells = [
            (1 << i, p) for i, p in enumerate(phases) if not (p & cut).bit_count() % 2
        ]
        eligible.append(sum(bit for bit, _ in cells))
        grid = []
        for side in (cut, full ^ cut):
            lines = {}
            for bit, p in cells:
                key = p & side
                lines[key] = lines.get(key, 0) | bit
            grid.append(tuple(lines.values()))
        grids.append(grid)
    return phases, cuts, eligible, grids


def close_rectangle(grid, forced, allowed):
    """Fill the projected product, and remove lines missing forced cells."""
    stripes = [sum(line for line in family if line & forced) for family in grid]
    required = stripes[0] & stripes[1]
    for family, opposite in zip(grid, reversed(stripes), strict=True):
        for line in family:
            # Choosing any cell here forces every crossing with a used
            # opposite line. A forbidden crossing excludes this whole line.
            if line & opposite & ~allowed:
                allowed &= ~line
    return required, allowed


def partition(size, forbid_full):
    phases, cuts, eligible, grids = setup(size)
    universe = (1 << len(phases)) - 1
    nodes = 0

    def search(forced, allowed):
        nonlocal nodes
        nodes += 1
        while True:
            occupied = 0
            for assigned in forced:
                if occupied & assigned:
                    return None
                occupied |= assigned
            unassigned = universe ^ occupied
            once = twice = thrice = 0
            grew = False
            for h, grid in enumerate(grids):
                old = forced[h]
                allowed[h] &= unassigned | old
                if old:
                    forced[h], allowed[h] = close_rectangle(grid, old, allowed[h])
                    if forced[h] & ~allowed[h]:
                        return None
                    if forbid_full and forced[h] == eligible[h]:
                        return None
                    grew |= forced[h] != old
                thrice |= twice & allowed[h]
                twice |= once & allowed[h]
                once |= allowed[h]
            if once != universe:
                return None
            single = unassigned & ~twice
            if not grew and not single:
                break
            for h, choices in enumerate(allowed):
                forced[h] |= single & choices
        if not unassigned:
            return forced
        # Prefer a cell with two options. All options remain in the search.
        target = next(bits((unassigned & ~thrice) or unassigned))
        for h, choices in enumerate(allowed):
            if target & choices:
                more = forced.copy()
                more[h] |= target
                answer = search(more, allowed.copy())
                if answer is not None:
                    return answer
        return None

    solution = search([0] * len(cuts), eligible.copy())
    if solution is not None:
        # Check a positive witness directly, without the propagation code.
        covered = set()
        for cut, mask in zip(cuts, solution, strict=True):
            chosen = {p for i, p in enumerate(phases) if mask >> i & 1}
            valid = {p for p in phases if (p & cut).bit_count() % 2 == 0}
            if not chosen <= valid or (forbid_full and chosen == valid):
                raise AssertionError("Ineligible rectangle")
            if covered & chosen or any(
                (p & cut) | (q & ~cut) not in chosen for p in chosen for q in chosen
            ):
                raise AssertionError("Invalid rectangle partition")
            covered.update(chosen)
        if covered != set(phases):
            raise AssertionError("Incomplete partition")
    return {
        "labels": size,
        "forbid_full": forbid_full,
        "nodes": nodes,
        "witness": solution,
    }


if __name__ == "__main__":
    reports = []
    for size, forbid_full, exists in (
        (6, True, True),
        (7, False, True),
        (7, True, False),
        (8, False, False),
    ):
        report = partition(size, forbid_full)
        if (report["witness"] is not None) != exists:
            raise AssertionError("Unexpected rectangle result")
        reports.append(report)
    print(json.dumps(reports, indent=2))
