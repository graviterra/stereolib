"""Exact seven-stick figure-eight checks, including a vertex on the Calvo disc."""
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools"))
from alkene_link_polynomial import bracket
from heptagon_motion_class import oriented_heptagon_xi, regular_heptagon
from ring_link_diagram import exact_diagram

# Twice the coordinates of Sato, The Geometric Shapes of Polygonal Knots,
# Fig. 2.1. The second fixture moves vertex 3 onto the triangle centroid.
SATO = ((-4, 0, 2), (2, 0, 2), (2, 2, 18), (-1, 2, -8),
        (2, -2, 14), (0, -2, 0), (0, 4, 0))
CENTROID = ((-12, 0, 6), (6, 0, 6), (-2, 4, 4), (-3, 6, -24),
            (6, -6, 42), (0, -6, 0), (0, 12, 0))


def vol(a, b, c, d):
    x, y, z = (tuple(v-w for v, w in zip(row, a)) for row in (b, c, d))
    return (x[0]*(y[1]*z[2]-y[2]*z[1]) - x[1]*(y[0]*z[2]-y[2]*z[0])
            + x[2]*(y[0]*z[1]-y[1]*z[0]))


def verify_regularization(p, q, den):
    """Recover each path's cubic independently by interpolation at four times."""
    assert den > 0
    start = [tuple(den*x for x in row) for row in p]
    for ids in combinations(range(7), 4):
        def f(t):
            return vol(*(tuple(x + t*(y-x) for x, y in zip(start[i], q[i])) for i in ids))
        z, plus, minus, two = map(f, (0, 1, -1, 2))
        even, odd = Fraction(plus+minus, 2)-z, Fraction(plus-minus, 2)
        cubic = (two-z-4*even-2*odd)/6
        coeffs = [z, odd-cubic, even, cubic]
        while coeffs and not coeffs[0]:
            coeffs.pop(0)
        assert coeffs and abs(coeffs[0]) > sum(map(abs, coeffs[1:]))


def binary_isotope_count():
    """Explicitly quotient all 128 binary words and all five rooted classes."""
    motion, ambient = set(), set()
    split_patterns = set()
    for word in product((0, 1), repeat=7):
        def traversal(start, step):
            return tuple(word[(start+step*j) % 7] for j in range(7))
        frames = [(traversal(k, d), d) for d in (1, -1) for k in range(7)]
        bracelet = min(w for w, _ in frames)
        for knot, sign in (("U", 0), ("L", 0), ("R", 0), ("F", -1), ("F", 1)):
            motion.add(min((w, knot, d*sign) for w, d in frames))
            ambient.add((bracelet, knot))
        if all(traversal(0, 1) != traversal(k, -1) for k in range(7)):
            split_patterns.add(bracelet)
    assert len(motion) == 74 and len(ambient) == 72
    assert sorted(map(sum, split_patterns)) == [3, 4]


def main():
    binary_isotope_count()
    assert all(3*x == a+b+c for x, a, b, c in
               zip(CENTROID[2], CENTROID[6], CENTROID[0], CENTROID[1]))
    # Taking the disjoint union with a trivial circle multiplies the bracket
    # by -A²-A^-². The standard figure-eight Jones polynomial then yields this
    # two-term result. It differs from all three other seven-stick knot types.
    for p in (SATO, CENTROID):
        (word,) = exact_diagram(p, [list(range(7))], (1, 2, 5))
        assert bracket((word, ()), oriented=True) == {-10: -1, 10: -1}
        mirror = tuple((-x, y, z) for x, y, z in p)
        for coords in (p, mirror):
            for k in range(7):
                w = coords[k:]+coords[:k]
                assert oriented_heptagon_xi(w) == 1
                assert oriented_heptagon_xi(w[::-1]) == -1
        assert oriented_heptagon_xi([tuple(Fraction(x, 9) for x in r) for r in p]) == 1
        assert oriented_heptagon_xi([tuple(x*10**30 for x in r) for r in p]) == 1
    assert regular_heptagon(SATO)[1] == 0
    q, d = regular_heptagon(CENTROID)
    assert d == 66
    verify_regularization(CENTROID, q, d)
    assert regular_heptagon(q)[1] == 0 and oriented_heptagon_xi(q) == 1
    # Approach the centroid from both transverse sides, without a knot change.
    for z in (-1, 1):
        neigh = [tuple(100*v for v in pt) for pt in CENTROID]
        x, y, h = neigh[2]
        neigh[2] = x, y, h+z
        assert oriented_heptagon_xi(neigh) == 1
    # Fractional collinear subdivisions can be valid for non-figure-eight inputs.
    flat = [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 1, 0),
            (2, 2, 0), (0, 2, 0), (-1, 1, 0)]
    q, d = regular_heptagon(flat)
    verify_regularization(flat, q, d)
    for invalid in (SATO[:-1], (SATO[0],)+SATO[:-1], [(0, 0, 0)]*7,
                    [(0, 0, 0), (3, 0, 0), (2, 0, 0), *flat[3:]],
                    [(0, 0, 0), (2, 2, 0), (0, 2, 0), (2, 0, 0),
                     (2, -2, 1), (0, -2, -1), (-1, -1, 0)]):
        try:
            regular_heptagon(invalid)
        except ValueError:
            pass
        else:
            raise AssertionError("invalid polygon accepted")
    print("The generic and exactly coplanar figure-eights both give Xi +1 "
          "for all seven starts, before and after reflection, and -1 in reverse.")
    print("Binary vertex labels give 74 straight-motion classes and 72 ambient PL classes.")


if __name__ == "__main__":
    main()
