"""Exact mirror path for a five-carbon cycle and its two triangulating bonds.

Run with python3. SymPy checks rational-function identities on the entire
parameter interval. All points and squared lengths use arbitrary units.
"""

from itertools import permutations

from sympy import Matrix, Rational, cancel, symbols, sympify


def circle(w):
    """Cosine and sine in the rational half-angle parameter."""
    w = sympify(w)
    return (1 - w**2) / (1 + w**2), 2 * w / (1 + w**2)


def frame(u, v):
    cu, su = circle(u)
    cv, sv = circle(v)
    return {
        "A": Matrix([0, 0, 0]),
        "B": Matrix([2, 0, 0]),
        "C": Matrix([0, 2, 0]),
        "D": Matrix([1, -cu, su]),
        "E": Matrix([-cv, 1, sv]),
    }


def volume(points, order):
    a, b, c, d = (points[name] for name in order)
    return cancel((b - a).cross(c - a).dot(d - a))


def check_projection():
    """Separate the projected closed triangles, including their boundaries."""
    # p and q represent the strictly positive cu and cv, proved in main().
    p, q = symbols("p q", positive=True)
    xy = {"A": (0, 0), "B": (2, 0), "C": (0, 2), "D": (1, -p), "E": (-q, 1)}
    for face, expected in [("ABC", 4), ("ABD", -2 * p), ("ACE", 2 * q)]:
        a, b, c = (Matrix(xy[name]) for name in face)
        assert Matrix.hstack(b - a, c - a).det() == expected

    # Each linear form vanishes exactly on the common vertices and strictly
    # separates all remaining vertices. By convexity, the common face is the
    # entire intersection. Within each nondegenerate triangle edges are simple.
    for positive_face, negative_face, (nx, ny) in [
        ("ABC", "ABD", (0, 1)),
        ("ABC", "ACE", (1, 0)),
        ("ABD", "ACE", (1, -1)),
    ]:
        common = set(positive_face) & set(negative_face)
        for face, sign in [(positive_face, 1), (negative_face, -1)]:
            for name in face:
                x, y = xy[name]
                value = sign * (nx * x + ny * y)
                if name in common:
                    assert value == 0
                else:
                    assert value > 0


def check_global_chart(u, v, pts):
    """Every embedded realization has unique finite hinge coordinates modulo SE(3)."""
    # The labelled triangle ABC has a unique proper normalization. Equal
    # squared distances 2 to A and B force x_D=1 and y_D²+z_D²=1;
    # the same calculation for A and C gives y_E=1 and x_E²+z_E²=1.
    x, y, z = symbols("x y z", real=True)
    trial = Matrix([x, y, z])
    for anchor, coord in (("B", x), ("C", y)):
        delta = trial - pts[anchor]
        assert (trial.dot(trial) - delta.dot(delta)).expand() == 4 * (coord - 1)

    # The only missing point of either rationally parameterized circle puts
    # that apex at the midpoint of nonincident BC, violating embeddedness.
    assert (pts["B"] + pts["C"]) / 2 == Matrix([1, 1, 0])
    for w in (u, v):
        c, s = circle(w)
        assert cancel(c**2 + s**2 - 1) == 0
        assert cancel(1 + c - 2 / (1 + w**2)) == 0
        assert cancel(1 - c - 2 * w**2 / (1 + w**2)) == 0
        assert cancel(s / (1 + c) - w) == 0
    # Conversely, for any circle point (c,s) with c != -1, w=s/(1+c)
    # reproduces both coordinates: numerators vanish modulo c²+s²-1.
    c, s = symbols("c s", real=True)
    for computed, expected in zip(circle(s / (1 + c)), (c, s)):
        numerator, _ = cancel(computed - expected).as_numer_denom()
        assert numerator.as_poly(s).rem((c**2 + s**2 - 1).as_poly(s)).is_zero

    # All finite chart points embed. Within each ear the edges form a rigid
    # nondegenerate triangle. BC has x+y=2; the other vertices have x+y<2.
    # AC meets the D ear only at A (x>0 elsewhere), AB the E ear only at A
    # (y>0 elsewhere). For -1<p,q<=1, p=cu, q=cv, BD has x>=1 and both E
    # edges have x<1. CE has y>=1 and both D edges have y<1. The only
    # remaining pair AD,AE has nonparallel projected rays except at the origin.
    cu, _ = circle(u)
    cv, _ = circle(v)
    for anchor, apex in (("B", "D"), ("C", "E")):
        normal = pts[anchor].cross(pts[apex])
        assert cancel(normal.dot(normal)) == 4
    projected = Matrix.hstack(pts["D"][:2, :], pts["E"][:2, :]).det()
    assert cancel(projected - (1 - cu * cv)) == 0
    assert cancel(projected - 2 * (u**2 + v**2) / ((1 + u**2) * (1 + v**2))) == 0
    flat = frame(0, 0)
    assert flat["D"] == -flat["E"]  # Opposite rays touch only at A.


def check_achirality(u, v, pts, edges):
    """The unmarked and isotope-marked fixed-length frameworks have different achiral sets."""
    graph = {frozenset(pair) for pair in edges}
    names = "ABCDE"
    symmetries = []
    for order in permutations(names):
        perm = dict(zip(names, order))
        if {frozenset({perm[i], perm[j]}) for i, j in edges} == graph:
            symmetries.append("".join(order))
    assert symmetries == ["ABCDE", "ACBED"]
    assert [g for g in symmetries if g[3] == "D"] == [names]

    # S is the proper rotation exchanging B and C in the normalized base.
    # R is the mirror fixing the labelled base. Thus in the global chart a
    # relabelling followed by proper normalization sends (u,v) to (-v,-u).
    rotate = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, -1]])
    mirror = Matrix.diag(1, 1, -1)
    assert rotate.det() == 1 and mirror.det() == -1
    perm = dict(zip(names, symmetries[1]))
    exchanged = frame(-v, -u)
    mirrored = frame(-u, -v)
    for name in names:
        assert rotate * pts[perm[name]] == exchanged[name]
        assert mirror * pts[name] == mirrored[name]
    # With all carbons equivalent by element, but only the displayed graph
    # automorphisms allowed, a mirror equals either chart representative just
    # when (u,v)=(0,0) or u=v. The former lies on the latter. Marking D
    # removes the swap, so the origin is the sole achiral conformation.
    assert (-v) - (-u) == u - v
    assert (-u) - (-v) == -(u - v)
    diagonal = frame(u, u)
    improper = rotate * mirror
    assert improper.det() == -1
    assert all(improper * diagonal[name] == diagonal[perm[name]] for name in names)


def main():
    if not __debug__:
        raise SystemExit("This validation requires Python assertions. Run without -O.")
    u, v, r = symbols("u v r", real=True)
    a, b = Rational(1, 3), Rational(1, 2)
    pts = frame(u, v)
    perimeter = {"AD": 2, "BD": 2, "BC": 8, "CE": 2, "AE": 2}
    edges = perimeter | {"AB": 4, "AC": 4}
    for (i, j), expected in edges.items():
        bond = pts[i] - pts[j]
        assert cancel(bond.dot(bond) - expected) == 0

    # Along the two legs |u| <= a and |v| <= b. For |r| <= 1 the
    # following identity bounds each projected flap height away from zero.
    for bound in (a, b):
        cu, _ = circle(bound * r)
        minimum, _ = circle(bound)
        excess = 2 * bound**2 * (1 - r**2) / ((1 + bound**2) * (1 + bound**2 * r**2))
        assert cancel(cu - minimum - excess) == 0 and minimum > 0
    check_projection()
    check_global_chart(u, v, pts)
    check_achirality(u, v, pts, edges)

    hd, he = (volume(pts, "ABC" + apex) for apex in "DE")
    assert cancel(hd - 4 * circle(u)[1]) == cancel(he - 4 * circle(v)[1]) == 0
    # Traverse r from +1 to -1 on each leg, first (a*r,b), then (-a,b*r).
    # On each leg an entire labelled tetrahedron has constant nonzero volume.
    assert he.subs({u: a * r, v: b}) == Rational(16, 5)
    assert hd.subs({u: -a, v: b * r}) == -Rational(12, 5)
    assert hd.subs(u, 0) == he.subs(v, 0) == 0
    # Leg 1 always has u < v. On leg 2 the unique crossing is v=-a,
    # with both folds nonzero and equal. Use equal-duration legs on [0,1].
    crossing_r = -a / b
    crossing_time = Rational(1, 2) + (1 - crossing_r) / 4
    assert a < b and crossing_r == -Rational(2, 3) and crossing_time == Rational(11, 12)
    assert hd.subs(u, -a) == he.subs(v, b * crossing_r) == -Rational(12, 5)

    start, end = frame(a, b), frame(-a, -b)
    reflect = Matrix.diag(1, 1, -1)
    assert all(end[k] == reflect * start[k] for k in start)
    # For either four-site control, nonplanarity means its one determinant
    # never vanishes. The opposite endpoint signs obstruct EVERY such path.
    for order in ("ABCD", "ABCE"):
        initial = volume(start, order)
        assert initial > 0 and volume(end, order) == -initial

    print("A-D-B-C-E-A, with or without AB and AC: exact embedded mirror path.")
    print("Six times oriented volume: ABCE = 16/5 on leg 1, ABCD = -12/5 on leg 2.")
    print("Protecting either ABCD or ABCE separately obstructs the labelled mirror.")
    print("Carbon exchange: all fixed-length mirror paths cross the achiral line u=v.")
    print("This path crosses at t=11/12. A distinct isotope at D keeps it chiral throughout.")


if __name__ == "__main__":
    main()
