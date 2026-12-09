"""Read Calvo's Xi on an embedded seven-edge figure-eight with rational coordinates.

The caller must establish figure-eight knot type independently. Xi is not a
figure-eight detector. Positions are ordered along the ring and no closure point
is repeated. Reference: J. A. Calvo, doi:10.1142/S0218216501000834, Eqs. (4,5).
"""
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from operator import index

from alkene_ring_linking import cross, dot, embedded, sub


def _integers(points):
    def rational(x):
        if isinstance(x, Fraction):
            return x
        try:
            return Fraction(index(x))
        except TypeError as exc:
            raise ValueError("coordinates must be exact integers or Fractions") from exc

    p = tuple(tuple(map(rational, row)) for row in points)
    if len(p) != 7 or any(len(row) != 3 for row in p):
        raise ValueError("expected seven vertices in 3D")
    d = lcm(*(x.denominator for row in p for x in row))
    return tuple(tuple(int(x*d) for x in row) for row in p)


def _volume(a, b, c, d):
    return dot(cross(sub(b, a), sub(c, a)), sub(d, a))


def regular_heptagon(points):
    """Return integer coordinates in general position and the perturbation denominator.

    The output is positively rescaled. Denominator 0 means no perturbation.
    For a degenerate input let p be its integerized coordinates and u_i=(i,i²,i³).
    For each ordered four-subset, the signed volume on p+t*u is a cubic with
    nonzero Vandermonde leading term. Choose D so its lowest nonzero term strictly
    dominates the sum of all higher terms for 0<t<=1/D. Thus every intermediate
    polygon is embedded and the integer endpoint D*p+u is in the same component.
    """
    p = _integers(points)
    embedded(p, [(i, (i+1) % 7) for i in range(7)])
    quadruples = tuple(combinations(range(7), 4))
    if all(_volume(*(p[i] for i in ids)) for ids in quadruples):
        return p, 0
    u = [(i, i*i, i**3) for i in range(7)]
    den = 2
    for i, *rest in quadruples:
        edges = [(sub(p[j], p[i]), sub(u[j], u[i])) for j in rest]
        coeffs = [0]*4
        for bits in product((0, 1), repeat=3):
            a, b, c = (edge[bit] for edge, bit in zip(edges, bits, strict=True))
            coeffs[sum(bits)] += dot(cross(a, b), c)
        if not coeffs[3]:
            raise ArithmeticError("vanishing moment-curve Vandermonde")
        k = next(k for k, value in enumerate(coeffs) if value)
        den = max(den, 1 + sum(abs(v) for v in coeffs[k+1:]) // abs(coeffs[k]))
    return tuple(tuple(den*y + z for y, z in zip(a, b, strict=True))
                 for a, b in zip(p, u, strict=True)), den


def _sign(x):
    return (x > 0) - (x < 0)


def _intersection(a, b, c, v, w):
    """Signed transverse intersection of [v,w] with the open oriented disc (a,b,c)."""
    start = _volume(a, b, c, v)
    end = _volume(a, b, c, w)
    if _sign(start) == _sign(end):
        return 0
    # The three determinants have the same strict sign exactly when the line
    # meets the triangle interior (barycentric coordinates at the intersection).
    sides = tuple(_sign(_volume(v, w, p, q)) for p, q in ((a, b), (b, c), (c, a)))
    return _sign(end-start) if sides[0] == sides[1] == sides[2] else 0


def oriented_heptagon_xi(points):
    """Return +1 or -1 assuming a previously verified heptagonal figure-eight."""
    v, _ = regular_heptagon(points)
    a, b, c = v[6], v[0], v[1]
    # Calvo's normals for Theta_3 and Theta_6 are (v7-v1)x(v2-v1).
    # The oriented triangle v7->v1->v2 has the opposite normal.
    theta3, theta6 = (-_sign(_volume(a, b, c, v[k])) for k in (2, 5))
    i34, i45, i56 = (_intersection(a, b, c, v[k], v[k+1]) for k in (2, 3, 4))
    value = ((theta3+theta6)*(i34+i45+i56) + (theta3-theta6)*(i34-i56)) // 2
    if abs(value) != 1:
        raise ValueError("input violates the figure-eight prerequisite for Xi")
    return value
