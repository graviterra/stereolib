"""Certify two distinct kinds of five-state point on one eight-site graph.

Run python3 -B validation/check_spin_symmetry_triple.py with SymPy. See
check_spin_symmetry_return.py for the Hamiltonian. Here both t and k vary
over positive values. The second point lies outside the two original cuts.

At each supplied box the three branches O, E, T (odd singlet, even singlet,
even triplet) have one simultaneous equality and minimize the full spectrum
there. The proof uses a polynomial contraction with exact integer bounds.
The physical dimensions are 1+1+3. No claim of global exhaustion is made.

There is also a local classification. Order the branches L, M, R by strictly
decreasing t slopes at the coincidence. Locally L wins to the left and R to
the right along the critical k cut. At nearby k compare M with L where L and
R coincide. If M is lower there, it wins between two distinct crossings.
Otherwise L passes directly to R. This follows by strict monotonicity of
the three pairwise differences and the implicit function theorem.

The sign deciding which side inserts M is the determinant sign of the
normalized polynomial Jacobian in L, M, R row order. At the solution each
row is a positive multiple of (1, -4 E_t, -4 E_k), where E is the physical
energy of that branch. Subtract row L from M and R after normalization.
Dividing the determinant by 16 times the positive t slope difference L-R
gives d(E_M - E_L)/dk along E_L = E_R. The test below certifies this sign
and the slope order on the entire box. These are local conclusions.

This is an exact-arithmetic computation and a written interpretation.
"""

from collections import defaultdict
from itertools import combinations
from math import comb

import sympy as sp
from check_spin_symmetry_return import (
    EVEN,
    ODD,
    TRIPLET,
    A,
    X,
    check_symmetry,
    projection,
    require,
)

B = sp.Symbol("B")  # (X, A, B) = (8E, 2t, 2k)
SCALE = 10**10
AXES = ((1, 0, 0), (0, 1, 0), (0, 0, 1))


def raising(m):
    """Total spin raising at M=m flips exactly one down spin to up."""
    src = list(combinations(range(8), 4 - m))
    dst = list(combinations(range(8), 3 - m)) if m < 4 else []
    rows = {bits: i for i, bits in enumerate(dst)}
    mat = sp.zeros(len(dst), len(src))
    for col, down in enumerate(src):
        for q in down:
            mat[rows[tuple(i for i in down if i != q)], col] = 1
    return mat


def highest_weight_polynomials():
    """Construct fixed spin and reflection sectors directly as joint kernels."""
    sectors = {}
    for m in range(5):
        h, reflection = projection(m, B)
        eye = sp.eye(h.rows)
        perm = eye.extract(reflection, range(h.rows))
        for parity in (-1, 1):
            equations = raising(m).col_join(perm - parity * eye)
            basis = equations.nullspace()
            if not basis:
                continue
            v = sp.Matrix.hstack(*basis)
            pivots = v.T.rref()[1]
            hv = h * v
            cols = range(v.cols)
            block = v.extract(pivots, cols).inv() * hv.extract(pivots, cols)
            require((hv - v * block).expand() == sp.zeros(h.rows, v.cols), "Invariance")
            poly = sp.Poly(block.charpoly(X).as_expr(), X, A, B, domain=sp.ZZ)
            sectors[m, parity] = poly
    total = sum((2 * s + 1) * f.degree(X) for (s, _), f in sectors.items())
    require(total == 256, "State count")
    return sectors


def translate(poly, center):
    """Integer coefficients of SCALE^deg P((center + u)/SCALE), |u_i| ≤ 1."""
    result = {
        powers: int(c) * SCALE ** (poly.total_degree() - sum(powers))
        for powers, c in poly.terms()
    }
    for idx, base in enumerate(center):
        dest = defaultdict(int)
        for key, coeff in result.items():
            d = key[idx]
            for r in range(d + 1):
                power = key[:idx] + (r,) + key[idx + 1 :]
                dest[power] += coeff * comb(d, r) * base ** (d - r)
        result = dest
    return result


def check_energy(poly, coeffs, occupied):
    """At a common root exclude every lower energy and count independent copies.

    All coefficients of (-1)^n P(u_X - v, u_A, u_B) in v are positive
    throughout the cube except the constant of an occupied sector, which
    vanishes at the common root. The linear coefficient then proves simplicity.
    """
    degree = poly.degree(X)
    for i in range(int(occupied), degree + 1):
        middle = (-1) ** (degree + i) * coeffs[i, 0, 0]
        error = sum(
            comb(a, i) * abs(c)
            for (a, b, d), c in coeffs.items()
            if a >= i and (a, b, d) != (i, 0, 0)
        )
        require(middle > error, "Uncertified lower-energy bound or multiplicity")


def contraction(rows):
    """Certify a unique zero of F on the closed unit cube.

    For J = DF(0), bound the row sums of |DF(u) - J| by termwise absolute
    coefficients times total degree. Then u - J^(-1) F(u) has Lipschitz
    constant at most 1/4 in sup norm and moves 0 by at most 1/2. It maps
    the cube strictly inside itself. The same bound ensures DF stays
    invertible throughout, with determinant sign that of J.
    """
    jac = sp.Matrix([[f[d] for d in AXES] for f in rows])
    inv = jac.inv()
    error = sp.Matrix(
        [sum(abs(c) * sum(key) for key, c in f.items() if sum(key) >= 2) for f in rows]
    )
    step = inv * sp.Matrix([f[0, 0, 0] for f in rows])
    require(2 * max(map(abs, step)) <= 1, "Newton step")
    require(4 * max(inv.applyfunc(abs) * error) <= 1, "Jacobian bound")
    return jac, error


def check_slopes(jac, error, orientation):
    """Use Jacobian minors to certify E_t(L) > E_t(M) > E_t(R)."""
    for i in range(3):
        require(jac[i, 0] > error[i], "Nonpositive energy derivative")
    for i, j in ((0, 1), (1, 2)):
        det = jac[i, 0] * jac[j, 1] - jac[i, 1] * jac[j, 0]
        bound = (
            (abs(jac[i, 0]) + abs(jac[i, 1])) * error[j]
            + (abs(jac[j, 0]) + abs(jac[j, 1])) * error[i]
            + 2 * error[i] * error[j]
        )
        require(det > bound, "Ambiguous slope order")
    require(sp.sign(jac.det()) == orientation, "Wrong orientation")


def certify(sectors, center, order, orientation):
    shifted = {q: translate(f, center) for q, f in sectors.items()}
    jac, error = contraction([shifted[q] for q in order])
    for q, poly in sectors.items():
        check_energy(poly, shifted[q], q in order)
    check_slopes(jac, error, orientation)
    print(f"One five-state point with |{SCALE} (8E, 2t, 2k) - {center}|∞ < 1")
    side = "above" if orientation < 0 else "below"
    print(
        f"  As t increases at k just {side} the point, (spin, parity) follows {order}"
    )


def main():
    check_symmetry()
    sectors = highest_weight_polynomials()
    certify(
        sectors, (-297620366268, 34467724645, 10474220630), (TRIPLET, EVEN, ODD), -1
    )
    certify(sectors, (-302189098206, 19593327441, 38494429313), (ODD, TRIPLET, EVEN), 1)
    print("Both triple points verified.")


if __name__ == "__main__":
    main()
