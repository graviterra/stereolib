"""Minimize and count subsets having a prescribed XOR, with additive costs.

Columns and the target are nonnegative binary masks. At a cut, retain exactly
the syndromes reachable from the left and completable from the right. This
is the usual linear-code trellis, translated by the target. For a feasible
target the number of live states is 2**(rank(left)+rank(right)-rank(all)).
Column order matters. Costs and witness masks use arbitrary precision.
"""

from dataclasses import dataclass


@dataclass(frozen=True)
class Minimum:
    cost: int
    count: int
    selected: tuple[int, ...]
    peak_states: int


def _coordinates(columns, target):
    """Rightmost independent columns are a basis adapted to every suffix."""
    pivots = {}

    def reduce_column(column):
        used = 0
        while column:
            p = column.bit_length() - 1
            if p not in pivots:
                break
            vector, combination = pivots[p]
            column ^= vector
            used ^= combination
        return column, used

    coords = [0] * len(columns)
    for i in reversed(range(len(columns))):
        rest, used = reduce_column(columns[i])
        if rest:
            pivots[rest.bit_length() - 1] = (rest, used ^ (1 << i))
            coords[i] = 1 << i
        else:
            coords[i] = used
    rest, start = reduce_column(target)
    return coords, None if rest else start


def minimum_xor(columns, target, costs=None):
    """Return the minimum, its multiplicity and one index set, or None.

    Counts distinguish indexed columns, even identical ones. A free zero
    column with zero cost doubles the number of minima.
    """
    columns = list(columns)
    costs = [1] * len(columns) if costs is None else list(costs)
    if len(costs) != len(columns) or any(
        type(i) is not int or i < 0 for i in [target, *columns, *costs]
    ):
        raise ValueError(
            "expected a nonnegative mask and cost per column and nonnegative target"
        )
    coords, start = _coordinates(columns, target)
    if start is None:
        return None
    live = {start: (0, 1, 0)}
    peak = 1
    for i, (delta, price) in enumerate(zip(coords, costs, strict=True)):
        nxt = {}
        bit = 1 << i
        for state, (cost, count, selected) in live.items():
            # No later column can change coordinate i.
            for use in (0, 1):
                child = state ^ delta if use else state
                if child & bit:
                    continue
                value = cost + price if use else cost
                previous = nxt.get(child)
                if previous is None or value < previous[0]:
                    nxt[child] = (value, count, selected | bit if use else selected)
                elif value == previous[0]:
                    nxt[child] = (value, count + previous[1], previous[2])
        live = nxt
        peak = max(peak, len(live))
    cost, count, selected = live[0]
    return Minimum(
        cost, count, tuple(i for i in range(len(columns)) if selected >> i & 1), peak
    )
