"""Exact support and mixture calculations on 15 ideal octahedral trans profiles.

Six distinct donors A-F. Reflection partners are combined in each profile.
The model assumes fractions are shared across all ideal pair measurements.
"""
import sys
from itertools import combinations, permutations
from pathlib import Path

from sympy import Matrix

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from stereo_observation_records import table_records


def intersections(all_states, constraints):
    supports = {all_states}
    for condition in constraints:
        supports.update({old & condition for old in supports})
    return supports


def main():
    pairs = list(combinations("ABCDEF", 2))
    states = [m for m in combinations(pairs, 3) if len(set().union(*m)) == 6]
    incidence = Matrix([[int(e in m) for m in states] for e in pairs])
    full = (1 << len(states)) - 1
    trans = [sum(1 << i for i, state in enumerate(states) if pair in state) for pair in pairs]
    cis = [full ^ mask for mask in trans]
    local = intersections(full, cis)
    assert intersections(full, cis + trans) == local
    assert sum(table_records([["T" if e in m else "C" for e in pairs] for m in states]).values()) == len(local)
    assert len(local) == 3264

    mer_masks = []
    trades = []
    # Complementary triples have the same facial/meridional relationship.
    for bc in combinations("BCDEF", 2):
        abc = ("A", *bc)
        rest = sorted(set("ABCDEF") - set(abc))
        internal_edges = [pairs.index(e) for e in combinations(abc, 2)]
        counts = [sum(incidence[e, j] for e in internal_edges) for j in range(len(states))]
        assert set(counts) == {0, 1}  # mer indicator equals sum of trans indicators
        mer = sum(1 << j for j, count in enumerate(counts) if count)
        assert mer.bit_count() == 9 and mer not in local and (full ^ mer) in local
        mer_masks.append(mer)
        coefficients = [0] * len(states)
        for p in permutations(range(3)):
            matching = tuple(sorted(tuple(sorted((a, rest[j]))) for a, j in zip(abc, p)))
            inversions = sum(i > j for i, j in combinations(p, 2))
            coefficients[states.index(matching)] = (-1) ** inversions
        assert coefficients.count(1) == coefficients.count(-1) == 3
        trades.append(coefficients)
    faces = intersections(full, cis + mer_masks)
    assert len(faces) == 5734 and len(faces - local) == 2470
    # Every trade moves mass between two disjoint equimolar populations.
    trade_matrix = Matrix(trades)
    assert (incidence * trade_matrix.T).is_zero_matrix
    assert incidence.rank() == 10 and trade_matrix.rank() == 5
    assert all(sum(incidence[i, j] for i in range(15)) == 3 for j in range(15))
    pivots = incidence.rref()[1]
    extra = [j for j in range(len(states)) if j not in pivots]
    joint_rows = []
    for j in extra:
        left, right, _ = states[j]
        row = [int(left in m and right in m) for m in states]
        assert row.count(1) == row[j] == 1
        joint_rows.append(row)
    assert incidence.col_join(Matrix(joint_rows)).rank() == 15
    print("15 trans profiles. Pair records: 3264. With mer predicates: 5734 (2470 added).")
    print("Pair-fraction rank 10. Ten facial permutation trades span the full dimension-five kernel.")
    print("Five sufficient simultaneous trans-pair frequencies:",
          ", ".join("/".join("".join(e) for e in states[j][:2]) for j in extra))
    print("ABC|DEF disjoint equal-weight mixtures with identical pair fractions:")
    for sign in (1, -1):
        print("  ", ", ".join(" ".join("".join(e) for e in m)
                              for m, value in zip(states, trades[0]) if value == sign))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
