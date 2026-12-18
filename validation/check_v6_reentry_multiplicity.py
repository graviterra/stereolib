"""Exact V6 multiplicity and weak-exchange checks using only SymPy.

Run python3 -B validation/check_v6_reentry_multiplicity.py

Exchange graph from Torrico and Plascak, https://arxiv.org/pdf/2011.12266v1,
Eq. (1). Use spins σ/2, nonnegative antiferromagnetic exchanges (x,y,z) and
field energy -B M. The calculation starts with local spin flips in fixed-M
bases. It needs no basis tables, projection operators or precomputed data.
"""

from itertools import combinations

import sympy as sp
from sympy import Rational as R

X, Y, Z, E, U = sp.symbols("x y z E u", real=True)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def exchanges():
    """Site order 1A, 2A, 3A, 1B, 2B, 3B. Each bit denotes a down spin."""
    for i, j in combinations(range(6), 2):
        if i // 3 == j // 3:
            yield i, j, X if i % 3 == 0 else Y
        elif i % 3 != j % 3:
            yield i, j, Z


def projection_polynomial(m):
    """Return det(E I - H_m) after constructing 4 H_m at zero field."""
    basis = [sum(1 << i for i in down) for down in combinations(range(6), 3 - m)]
    rows = {bits: i for i, bits in enumerate(basis)}
    h = sp.zeros(len(basis))
    for i, j, strength in exchanges():
        for bits, row in rows.items():
            if ((bits >> i) ^ (bits >> j)) & 1:
                h[row, row] -= strength
                h[row, rows[bits ^ (1 << i) ^ (1 << j)]] += 2 * strength
            else:
                h[row, row] += strength
    require(h == h.T, f"Asymmetric Hamiltonian for M={m}")
    char = h.charpoly()
    return char.as_expr().subs(char.gen, 4 * E) / 4**h.rows


def spin_polynomials():
    """Each spin S contributes once to each projection |M| ≤ S."""
    above = sp.S.One
    result = []
    for m in range(3, -1, -1):
        current = projection_polynomial(m)
        quotient, remainder = sp.div(current, above, E)
        require(remainder == 0, f"Inexact quotient at M={m}")
        result.append(sp.factor(quotient))
        above = current
    result.reverse()
    degrees = [sp.degree(p, E) for p in result]
    require(degrees == [5, 9, 5, 1], f"Wrong multiplet counts {degrees}")
    require(sum((2 * s + 1) * n for s, n in enumerate(degrees)) == 64, "State count")
    print("Multiplet counts by spin", degrees)
    return result


def verify_low_blocks(polys):
    """Compare the derived quotients with the proposed cubic and quartic."""
    s = -X - Y / 2 - 3 * Z / 2 - E
    d = Z * (X - Z)
    ell = (4 * Y - X - 5 * Z) / 2
    r = s**2 + 4 * Z * s + 4 * Z**2 - (X - Y) ** 2 - Y * Z
    cubic = (s + 2 * (X - Z) + Y) * r + 2 * d * (ell - s)
    quartic = (s + (X + 2 * Y + 3 * Z) / 2) * cubic - d * r
    for spin, factor in enumerate((cubic, quartic)):
        require(sp.rem(polys[spin], factor, E) == 0, f"Missing factor at spin {spin}")
    print("Cubic and quartic divide the corresponding spin polynomials.")


def sign(value):
    """Exact sign in a real quadratic field using rational comparisons only."""
    a, term = sp.expand(value).as_coeff_Add()
    if not term:
        return sp.sign(a)
    b, radical = term.as_coeff_Mul()
    n = radical**2
    require(n.is_Rational and radical.is_positive, f"Unexpected surd {value}")
    if sp.sign(a) == sp.sign(b) or not a:
        return sp.sign(b)
    return sp.sign(a) * sp.sign(a**2 - b**2 * n)


def shift(poly, point, energy):
    """Coefficients in ascending powers of the downward energy shift u."""
    expr = poly.subs(dict(zip((X, Y, Z), point, strict=True)))
    signed = (-1) ** sp.degree(poly, E) * expr.subs(E, energy - U)
    return sp.Poly(signed, U).all_coeffs()[::-1]


def lower_order(poly, point, energy):
    """Nonnegative coefficients exclude roots at any u > 0."""
    signs = [sign(c) for c in shift(poly, point, energy)]
    require(signs[-1] == 1 and -1 not in signs, f"Failed lower bound {point}, {energy}")
    return signs.index(1)


def check_multiplicities(polys):
    # Each order counts a multiplet, with all projections tied only at B=0.
    z = (2 * sp.sqrt(85) - 13) / 19
    y = (1 + 5 * z) / 4
    seam = (1 + sp.sqrt(13)) / 2
    panel = (1, R(1, 2), R(3, 10))
    cases = [
        # (x, y, z), field, ground energy, orders, dimension
        ((1, y, z), 0, -1 - y / 2 - 3 * z / 2, (2, 1, 0, 0), 5),
        ((43, 24, 7), 0, -R(149, 2), (1, 1, 0, 0), 4),
        ((1, 0, 1), 0, -R(5, 2), (2, 1, 0, 0), 5),
        ((1, seam, 1), 0, -R(5, 2) - seam / 2, (2, 1, 0, 0), 5),
        ((1, 3, 1), 0, -2 - sp.sqrt(7), (1, 1, 0, 0), 4),
        ((1, 1, 1), 0, -3, (1, 0, 0, 0), 1),
        ((1, 1, 1), 2, -4, (0, 3, 2, 0), 5),
        ((1, 1, 0), 0, -R(3, 2), (4, 4, 0, 0), 16),
        ((1, 1, 3), 6, -12, (0, 0, 3, 1), 4),
        (panel, R(31, 20), -R(67, 20), (0, 0, 1, 0), 1),
        (panel, R(39, 20), -R(83, 20), (0, 0, 1, 1), 2),
    ]
    for point, field, energy, expected, dim in cases:
        orders = tuple(
            lower_order(poly, point, energy + spin * field)
            for spin, poly in enumerate(polys)
        )
        require(orders == expected, f"Wrong orders {orders} at {point}, B={field}")
        count = sum(n * (1 if field else 2 * s + 1) for s, n in enumerate(orders))
        require(count == dim, f"Wrong dimension {count} at {point}, B={field}")
        print(f"{point}, B={field}, orders {orders}, dimension {count}")


def check_panel(polys):
    """Bracket each low-spin minimum and test the printed Eq. (20)."""
    point = (1, R(1, 2), R(3, 10))
    printed = -(11 + sp.sqrt(645)) / 20
    for p in polys:
        require(lower_order(p, point, printed) == 0, "Eq. (20) meets the spectrum")
    unit = 10**12
    e2 = -R(1, 4)
    require(lower_order(polys[2], point, e2) == 1, "Wrong spin-2 minimum")
    for spin, numerator in enumerate((-1786385555861, -1790781781156)):
        lo, hi = R(numerator, unit), R(numerator + 1, unit)
        p = polys[spin]
        require(lower_order(p, point, lo) == 0, "Root at lower endpoint")
        require(sign(shift(p, point, hi)[0]) == -1, "Missing sign change")
        print(f"Fig. 2(b), spin {spin}, {lo} < minimum < {hi}")
        if spin == 1:
            require(e2 - hi == R(1540781781155, unit), "Crossing lower bound")
            require(e2 - lo == R(1540781781156, unit), "Crossing upper bound")
    require(sign(printed + R(31, 20) - e2) == -1, "Printed ordering at B=1.55")


def weak_terms(poly, expected_slope):
    """Implicit derivatives of the full spin quotient at a simple root, 0 ≤ y < x."""
    base = {E: -2 * X + Y / 2, Z: 0}
    expanded = sp.expand(poly)

    def derivative(e, z):
        return sp.factor(sp.diff(expanded, E, e, Z, z).subs(base))

    slope = derivative(1, 0)
    require(derivative(0, 0) == 0, "Missing decoupled level")
    require(sp.expand(slope - expected_slope) == 0, "Wrong root derivative")
    require(derivative(0, 1) == 0, "Unexpected first-order shift")
    c = sp.factor(-derivative(0, 2) / (2 * slope))
    k = sp.factor(-(derivative(0, 3) / 6 + derivative(1, 1) * c) / slope)
    return c, k


def check_weak_gap(polys):
    # Both expected E derivatives are strictly positive for 0 ≤ y < x.
    d = X - Y
    c0, k0 = weak_terms(polys[0], 6 * X * d**3)
    c1, k1 = weak_terms(polys[1], 27 * X**3 * d**3 * (5 * X - 2 * Y) ** 2 / 8)
    require(sp.cancel(c0 + (7 * X - 4 * Y) / (24 * X * d)) == 0, "Singlet z² term")
    require(sp.cancel(k0 + (2 * X - 5 * Y) / (36 * X**2 * d)) == 0, "Singlet z³ term")
    require(sp.cancel(c1 + (29 * X - 28 * Y) / (72 * X * d)) == 0, "Triplet z² term")
    require(
        sp.cancel(k1 + (50 * X - 61 * Y) / (324 * X**2 * d)) == 0, "Triplet z³ term"
    )
    quadratic = sp.factor(c1 - c0)
    cubic = sp.factor(k1 - k0)
    require(sp.cancel(quadratic - (2 * Y - X) / (9 * X * (X - Y))) == 0, "Gap at z²")
    require(
        sp.cancel(cubic + 4 * (2 * X - Y) / (81 * X**2 * (X - Y))) == 0, "Gap at z³"
    )
    require(quadratic.subs(Y, X / 2) == 0, "Quadratic term at y=x/2")
    require(
        sp.cancel(cubic.subs(Y, X / 2) + 4 / (27 * X**2)) == 0, "Cubic term at y=x/2"
    )
    print(f"Triplet minus singlet at z² and z³: {quadratic}, {cubic}")


def main():
    polys = spin_polynomials()
    verify_low_blocks(polys)
    check_multiplicities(polys)
    check_panel(polys)
    check_weak_gap(polys)
    print("All fixed-projection checks passed.")


if __name__ == "__main__":
    main()
