"""Exact event test for straight bonds between conformally transformed vertices.

Uses SymPy exact real roots. The path parameter is t in [0, 1], a=t*d.
Tested predicates include closed edge intersections and ordered tetrahedron
degeneracy. This checks the specified path; it does not search other paths.
"""

from functools import cache
from itertools import combinations, pairwise
from operator import index

import sympy as sp

T = sp.Symbol("t", real=True)


def _vec(row):
    v = sp.Matrix(row)
    if v.shape != (3, 1) or any(a.is_Rational is not True for a in v):
        raise ValueError("expected a rational point or direction in three dimensions")
    return v


def _r(verts, d):
    """Homogeneous rows of the conformal image, before positive normalization."""
    for v in verts:
        q = v.dot(v)
        yield v - T * d * q, 1 - 2 * T * d.dot(v) + T**2 * d.dot(d) * q


def orientation_polynomial(points, direction):
    """Signed four-point determinant multiplied by the four positive denominators."""
    if len(points) != 4:
        raise ValueError("four points required")
    v, d = [_vec(p) for p in points], _vec(direction)
    m = sp.Matrix([list(p) + [1] for p in v])
    q = sp.Matrix([p.dot(p) for p in v])
    value = m.det()
    for j, coeff in enumerate([*list(T * d), T**2 * d.dot(d)]):
        cols = m.copy()
        cols[:, j] = q
        value -= coeff * cols.det()
    return sp.Poly(value, T, domain=sp.QQ)


def _roots(poly):
    """Distinct exact roots on the closed time interval; zero means persistent."""
    poly = sp.Poly(poly, T, domain=sp.QQ)
    if poly.is_zero:
        return None
    return {x for x in poly.real_roots() if 0 <= x <= 1}


def _sign(v):
    value = sp.sign(sp.simplify(v))
    if value not in (-1, 0, 1):
        raise ArithmeticError("could not establish an exact real sign")
    return int(value)


def _hit(a, b, c, d):
    u, v, w = b - a, d - c, c - a
    normal = u.cross(v)
    den = sp.expand(normal.dot(normal))
    if _sign(den):
        if _sign(w.dot(normal)):
            return False
        x = w.cross(v).dot(normal)
        y = w.cross(u).dot(normal)
        return all(_sign(s) >= 0 for s in (x, den - x, y, den - y))
    if any(_sign(s) for s in w.cross(u)):
        return False
    x, y = w.dot(u), (d - a).dot(u)
    full = u.dot(u)
    return not (
        all(_sign(z) < 0 for z in (x, y)) or all(_sign(z - full) > 0 for z in (x, y))
    )


def first_obstruction(points, bonds, direction, tetrahedra=()):
    """Return one exact obstruction and time, or None for this entire path.

    The name denotes the first obstruction the predicate list finds; the
    reported time need not be the earliest one chronologically. Isolated
    atoms are checked against nonincident bonds. Input vertices must be
    distinct. A vertex reaching the conformal pole is an obstruction.
    """
    pts = tuple(_vec(p) for p in points)
    d = _vec(direction)
    if len({tuple(p) for p in pts}) != len(pts):
        raise ValueError("coincident input vertices")
    es = [tuple(sorted(map(index, e))) for e in bonds]
    tt = [tuple(map(index, v)) for v in tetrahedra]
    for ids, n in [(e, 2) for e in es] + [(z, 4) for z in tt]:
        if (
            len(set(ids)) != n
            or len(ids) != n
            or any(i < 0 or i >= len(pts) for i in ids)
        ):
            raise ValueError("invalid atom indices")
    if len(set(es)) != len(es):
        raise ValueError("duplicate bonds")
    raw = tuple(_r(pts, d))
    for i, (_, den) in enumerate(raw):
        roots = _roots(den)
        if roots:
            return "pole", (i,), min(roots)

    @cache
    def point(i, t):
        x, den = raw[i]
        return (x.subs(T, t) / den.subs(T, t)).applyfunc(sp.simplify)

    @cache
    def triple(ids):
        i, j, k = ids
        a, da = raw[i]
        b, db = raw[j]
        c, dc = raw[k]
        cross = (da * b - db * a).cross(da * c - dc * a)
        g = sp.Poly(0, T, domain=sp.QQ)
        for comp in cross:
            g = g.gcd(sp.Poly(comp, T, domain=sp.QQ))
        return _roots(g)

    def times(events):
        s = sorted({sp.S.Zero, sp.S.One, *events})
        return s + [(a + b) / 2 for a, b in pairwise(s)]

    for z in tt:
        roots = _roots(orientation_polynomial([pts[i] for i in z], d))
        if roots is None or roots:
            return "tetrahedron", z, sp.S.Zero if roots is None else min(roots)

    for e, f in combinations(es, 2):
        common = set(e) & set(f)
        if common:
            (h,) = common
            (i,) = set(e) - common
            (j,) = set(f) - common
            ev = triple(tuple(sorted((i, h, j))))
            # If permanently collinear, no order can change without a pair of
            # vertices coinciding, impossible for this injective map.
            for t in [sp.S.Zero] if ev is None else sorted(ev):
                if (
                    _sign((point(i, t) - point(h, t)).dot(point(j, t) - point(h, t)))
                    > 0
                ):
                    return "incident-overlap", (i, h, j), t
            continue
        ids = (*e, *f)
        ev = _roots(orientation_polynomial([pts[i] for i in ids], d))
        if ev is None:
            isolated = set()
            for v in combinations(sorted(ids), 3):
                isolated.update(triple(v) or ())
            candidates = times(isolated)
        else:
            candidates = sorted(ev)
        for t in candidates:
            if _hit(*(point(i, t) for i in ids)):
                return "bond-intersection", ids, t

    isolated_vertices = set(range(len(pts))) - {i for e in es for i in e}
    for i in isolated_vertices:
        for e in es:
            j, k = e
            ev = triple(tuple(sorted((i, j, k))))
            for t in [sp.S.Zero] if ev is None else sorted(ev):
                if (
                    _sign((point(i, t) - point(j, t)).dot(point(i, t) - point(k, t)))
                    <= 0
                ):
                    return "vertex-on-bond", (i, j, k), t
    return None
