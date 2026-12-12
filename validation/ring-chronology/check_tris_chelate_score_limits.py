"""Compare the aggregate and pairwise skew scores outside the ideal octahedron."""
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "tools"))
from tris_chelate_handedness import report


def skew_case():
    # (axial midpoint, transverse radius, two transverse direction cosines).
    rows = [(-Q(21, 29), Q(20, 29), 1, 0),
            (-Q(20, 29), Q(21, 29), Q(4, 5), Q(3, 5)),
            (Q(119, 169), Q(120, 169), Q(3, 5), Q(4, 5))]
    return [[[x, sign * r * y, sign * r * z] for sign in (1, -1)] for x, r, y, z in rows]


def rotated_first(pairs, axis):
    # Proper rational rotation of just one chelate about a line through the metal.
    t = Q(1, 1000)
    c, s = (1 - t*t)/(1 + t*t), 2*t/(1 + t*t)
    a, b = (axis + 1) % 3, (axis + 2) % 3
    first = []
    for v in pairs[0]:
        w = list(v)
        w[a], w[b] = c*v[a] - s*v[b], s*v[a] + c*v[b]
        first.append(w)
    return [first, *pairs[1:]]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def main():
    pairs = skew_case()
    signs = []
    for geometry in (pairs, rotated_first(pairs, 1), rotated_first(pairs, 2)):
        for (a, b), (a0, b0) in zip(geometry, pairs):
            assert dot(a,a) == dot(b,b) == 1
            assert dot(a,b) == dot(a0,b0) and abs(dot(a,b)) < Q(1, 20)
        result = report({"metal": [0,0,0], "chelates": geometry})
        assert result["unanimous_skew_line_reading"] == "Lambda"
        assert all(Q(x) < 0 for x in result["skew_scores_12_13_23"])
        h = Q(result["H"])
        signs.append((h > 0) - (h < 0))
    assert signs == [0, 1, -1]
    # A reflection, a unit change, and translation of an ideal reference frame.
    ideal = [[[1,0,0],[0,1,0]],[[-1,0,0],[0,0,1]],[[0,-1,0],[0,0,-1]]]
    for handed in (1, -1):
        origin = [3, 1, -4]
        points = [[[origin[i] + 2*x*(handed if i==0 else 1) for i,x in enumerate(v)]
                   for v in pair] for pair in ideal]
        result = report(json.loads(json.dumps({"metal": origin, "chelates": points})))
        assert Q(result["H"]) == -108 * handed * 2**7
        assert list(map(Q,result["skew_scores_12_13_23"])) == [-4 * handed * 2**5] * 3
    print("Three unit-radius frames have identical three chelate bite angles and three negative skew scores.")
    print("Aggregate signs for collinear midpoints and two proper single-chelate perturbations:", signs)
    print("Exact ideal translation, radius scaling and reflection controls passed.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    main()
