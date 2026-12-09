"""Exact small-graph independent verification of four boundary fans and cut witnesses."""

import sys
from itertools import combinations, pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from tetrahedral_boundary_fans import boundary_fans


def check(n, edges, marked):
    marked = set(marked)
    adj = [set() for _ in range(n)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)

    def boundary_after_cut(root, cut):
        seen = {root}
        q = [root]
        end = set()
        for i in q:
            for j in adj[i] - seen - set(cut):
                seen.add(j)
                if j in marked:
                    q.append(j)
                else:
                    end.add(j)
        return end

    fans = boundary_fans(n, edges, marked)
    for root, w in fans.items():
        used = set()
        for row in w.paths:
            assert row[0] == root and row[-1] not in marked and set(row[1:-1]) <= marked
            assert len(set(row)) == len(row) and not used.intersection(row[1:])
            used.update(row[1:])
            assert all(b in adj[a] for a, b in pairwise(row))
        if not w.full:
            assert set(w.cut) <= set(range(n)) - {root}
            assert len(w.paths) == len(w.cut) and not boundary_after_cut(root, w.cut)
        # Independent brute-force lower-bound test, allowing cuts at the boundary.
        for k in range(len(w.paths)):
            assert all(
                boundary_after_cut(root, c)
                for c in combinations(set(range(n)) - {root}, k)
            )
    return fans


def main():
    bridge = [(a, b) for a in (0, 1) for b in (2, 3, 4)]
    h = [(i, 5 + 2 * (i - 2) + j) for i in (2, 3, 4) for j in (0, 1)]
    # Full C5H6 and C5H8 constitutions, with and without marking their CH2 centers.
    prop = [*bridge, (0, 1), *h]
    bcp = [*bridge, *h, (0, 11), (1, 12)]
    for marks in ({0, 1}, set(range(5))):
        a = check(11, prop, marks)
        b = check(13, bcp, marks)
        assert all(len(a[h].paths) == 3 and a[h].cut == (2, 3, 4) for h in (0, 1))
        assert all(b[h].full for h in marks)
    cube = [(i, i ^ k) for i in range(8) for k in (1, 2, 4) if i < i ^ k] + [
        (i, i + 8) for i in range(8)
    ]
    assert all(w.full for w in check(16, cube, set(range(8))).values())
    k5 = list(combinations(range(5), 2))
    assert all(w.cut == () for w in check(5, k5, set(range(5))).values())
    assert check(1, [], set()) == {}
    for n, e, m in [
        (2, [(0, 1), (1, 0)], set()),
        (2, [(1, 1)], set()),
        (2, [(0, 1)], {1}),
    ]:
        try:
            boundary_fans(n, e, m)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid graph accepted")
    print(
        "Boundary fans and minimum cuts verified on [1.1.1]propellane, bicyclo[1.1.1]pentane, cubane and a closed marked block."
    )


if __name__ == "__main__":
    main()
