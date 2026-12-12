"""Check common-threshold mixtures by exact means, complete small tables and ring closure."""
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from alkene_depth_mixtures import decompose


def verify(data: dict) -> dict:
    """Read the result independently of threshold order and scaled coordinates."""
    rows = decompose(data)["mixture"]
    means = list(map(Fraction, data["means"]))
    weights = {}
    for row in rows:
        w = Fraction(row["weight"])
        h = tuple(row["heights"])
        assert h not in weights and w > 0
        weights[h] = w
        assert len(h) == len(means) and all(type(x) is int for x in h)
        assert all((x - p) % data["step"] == 0 for x, p in zip(h, data["residues"], strict=True))
        assert all(lo <= h[v] - h[u] <= hi for u, v, lo, hi in data["edges"])
        assert all(h[i] == x for i, x in data.get("anchors", []))
    assert len(weights) <= len(means)+1 and sum(weights.values()) == 1
    assert [sum(h[i]*w for h, w in weights.items()) for i in range(len(means))] == means
    return weights


def finite_tables() -> int:
    tested = 0
    for step in (1, 2, 3, 5):
        p = [-4, 1, 6]
        edges = []
        for u, v in ((0, 1), (1, 2), (2, 0), (0, 1), (2, 2)):
            delta = p[v] - p[u]
            edges.append([u, v, delta-step, delta+step])
        # The two edges incident with anchored vertex 0 make this finite
        # Cartesian box exhaustive before any other edge is imposed.
        candidates = product([p[0]], range(p[1]-step, p[1]+step+1), range(p[2]-step, p[2]+step+1))
        legal = {h for h in candidates if all((x-y) % step == 0 for x, y in zip(h, p, strict=True))
                 and all(lo <= h[v]-h[u] <= hi for u, v, lo, hi in edges)}
        assert len(legal) == 7
        for a, b in product(legal, repeat=2):
            means = [str(Fraction(2*x+3*y, 5)) for x, y in zip(a, b, strict=True)]
            data = {"means": means, "step": step, "residues": p, "edges": edges, "anchors": [[0, p[0]]]}
            assert verify(data).keys() <= legal
            tested += 1
    return tested


def ring() -> None:
    # Four matched E cores with zero-depth spacers: in twice-shoulder-height
    # units each successive junction displacement is +1 or -1, including closure.
    edges = [[i, (i+1) % 4, -1, 1] for i in range(4)]
    data = {"step": 2, "residues": [0, 1, 0, 1], "means": [0, "1/3", "-2/3", "-0.2"],
            "anchors": [[0, 0]], "edges": edges}
    lifts = verify(data)
    assert lifts == {(0, -1, -2, -1): Fraction(1, 3),
                     (0, 1, 0, -1): Fraction(4, 15), (0, 1, 0, 1): Fraction(2, 5)}
    # Both choices occur in positive-weight joint lifts. An independent
    # choice can place vertices 1 and 2 three units apart across one E core.
    assert any(h[1] == 1 for h in lifts) and any(h[2] == -2 for h in lifts)
    assert not -1 <= -2 - 1 <= 1


def invalid_inputs() -> None:
    base = {"step": 2, "residues": [0, 1], "means": [0, "1/3"], "edges": [[0, 1, -1, 1]]}
    for change in (
        {"step": 0}, {"step": True}, {"means": [False, "1/3"]}, {"means": [0, 0.25]},
        {"means": [0, "1/0"]}, {"means": [0, "nan"]}, {"means": []}, {"means": [0, 3]},
        {"residues": [0, 1.0]}, {"edges": [[0, 1, 0, 1]]}, {"edges": [[0, 1, -1, 2]]},
        {"edges": [[0, 2, -1, 1]]}, {"edges": [[0, 1, 1, -1]]}, {"anchors": [[0, 2]]},
        {"means": [0, 0], "anchors": [[1, 0]]}, {"anchors": [[-1, 0]]}, {"coordinates": []},
    ):
        try:
            decompose(base | change)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid record {change}")


def main() -> None:
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    tested = finite_tables()
    ring()
    invalid_inputs()
    assert verify({"step": 3, "residues": [], "means": [], "edges": []}) == {(): 1}
    assert len(verify({"step": 7, "residues": [-4, 8, 3], "means": ["-3", "10", "6"], "edges": []})) == 4
    print(f"{tested} rational mixtures matched complete small-graph tables at steps 1, 2, 3 and 5.")
    print("Four E cores: weights 1/3, 4/15 and 2/5 give the registered means with ring closure in every lift.")


if __name__ == "__main__":
    main()
