"""Check the eight-site sector polynomials and three transverse sweeps.

Run python3 -B validation/check_spin_crosscuts.py with SymPy. The operators
are built independently on all 256 states using tensor products of Pauli
matrices. Total-spin projectors at zero magnetization select one copy of
each multiplet. Compare with the highest-weight construction, then reuse
the root-isolation routines of check_spin_symmetry_return.py.

All certificate comparisons are rational. The finite differences below
check local slope magnitudes and do not replace the triple-point proof.
"""

from itertools import pairwise

import sympy as sp
from check_spin_symmetry_return import (
    EVEN,
    ODD,
    TRIPLET,
    A,
    X,
    events,
    minima,
    require,
    sample,
)
from check_spin_symmetry_triple import B, highest_weight_polynomials


def pauli_operators():
    """Construct 8H = H0 + A D35 + B D26, total spin square and reflection."""
    eye = sp.SparseMatrix(sp.eye(2))
    axes = (
        sp.SparseMatrix([[0, 1], [1, 0]]),
        sp.SparseMatrix([[0, 1], [-1, 0]]),  # i times sigma_y
        sp.SparseMatrix([[1, 0], [0, -1]]),
    )

    def site(axis, i):
        return sp.kronecker_product(*(axis if j == i else eye for j in range(8)))

    x, y, z = ([site(axis, i) for i in range(8)] for axis in axes)

    def dot(i, j):
        return x[i] * x[j] - y[i] * y[j] + z[i] * z[j]

    zero = sp.SparseMatrix.zeros(256)
    sx, sy, sz = (sum(matrices, zero) for matrices in (x, y, z))
    spin = (sx**2 - sy**2 + sz**2) / 4
    ring = sum((dot(i, (i + 1) % 8) for i in range(8)), zero)
    constant = 2 * ring + 4 * (dot(0, 2) + dot(0, 6))
    terms = constant, dot(3, 5), dot(2, 6)

    def reflect(state):
        # Site zero is the most significant bit of the tensor product.
        bits = format(state, "08b")
        return int(bits[0] + bits[:0:-1], 2)

    reflection = sp.SparseMatrix(256, 256, {(reflect(i), i): 1 for i in range(256)})
    require(reflection**2 == sp.SparseMatrix.eye(256), "Reflection order")
    require(spin * reflection == reflection * spin, "Incompatible projections")
    for term in terms:
        for op in (sz, spin, reflection):
            require(term * op == op * term, "Broken symmetry")
    indices = [i for i in range(256) if sz[i, i] == 0]
    require(len(indices) == 70, "Wrong zero-magnetization dimension")
    return [sp.Matrix(op.extract(indices, indices)) for op in (spin, reflection, *terms)]


def pauli_polynomials():
    """Compute a polynomial per joint eigenspace, including exact rank checks."""
    spin, reflection, *terms = pauli_operators()
    identity = sp.eye(spin.rows)
    total = sp.zeros(spin.rows)
    expected_ranks = [3, 2, 5, 4, 3, 2, 1, 0, 0]
    ranks = []
    sectors = {}
    levels = [s * (s + 1) for s in range(5)]
    for s, level in enumerate(levels):
        projector = identity
        for other in levels:
            if other != level:
                projector = projector * (spin - other * identity) / (level - other)
        for parity in (-1, 1):
            p = projector * (identity + parity * reflection) / 2
            require(p * p == p, "Projector not idempotent")
            require(spin * p == level * p and reflection * p == parity * p, "Label")
            total += p
            columns = p.columnspace()
            if not columns:
                continue
            basis = sp.Matrix.hstack(*columns)
            inverse = (basis.T * basis).inv() * basis.T
            h, t, k = (inverse * m * basis for m in terms)
            characteristic = (h + A * t + B * k).charpoly(X).as_expr()
            sectors[s, parity] = sp.Poly(characteristic, X, A, B, domain=sp.ZZ)
            shifted = sp.Poly(characteristic.subs(X, X + A + B), X, A, B)
            rank = (sp.eye(t.rows) - t).rank()
            require((sp.eye(k.rows) - k).rank() == rank, "Different coupling ranks")
            require(shifted.degree(A) == shifted.degree(B) == rank, "Shifted degree")
            ranks.append(rank)
    require(total == identity, "Incomplete projection")
    require(ranks == expected_ranks, "Unexpected interpolation bounds")
    require(sectors == highest_weight_polynomials(), "Polynomial disagreement")
    print("All nine Pauli sector polynomials agree. Shifted degrees", ranks)
    return sectors


def crosscut(sectors, t2, count, expected, bracket=None):
    """At fixed 2t, reparameterize as A = 4k for the interval [2,4]."""
    polys = {
        label: sp.Poly(f.as_expr().subs(A, t2).subs(B, A / 2), X, A)
        for label, f in sectors.items()
    }
    isolated = events(polys)
    require(len(isolated) == count, "Unexpected number of collisions")
    starts = [sp.Integer(2)] + [hi for _, hi, _ in isolated]
    ends = [lo for lo, _, _ in isolated] + [sp.Integer(4)]
    cells = [minima(polys, sample(u, v)) for u, v in zip(starts, ends, strict=True)]
    path = [cells[0]]
    for (lo, hi, pair), (left, right) in zip(isolated, pairwise(cells), strict=True):
        if left == right:
            continue
        require(pair == {ODD, EVEN}, "Unexpected crossing pair")
        require(bracket is not None, "Unexpected singlet switch")
        require(bracket[0] <= lo / 2 <= hi / 2 <= bracket[1], "Wrong 2k bracket")
        path.append(right)
    require(path == expected, "Unexpected ordering")
    print(f"t={sp.Rational(t2, 2)}. {count} collisions. (ground, lowest singlet) {path}")
    if bracket:
        print(f"  Singlet switch at 2k in {bracket}")


def opening_rate(sectors, a0, b0, order, estimate):
    """Near box center, compare a signed-width central difference to the audit."""
    a = sp.Rational(a0, 10**10)
    b = sp.Rational(b0, 10**10)
    step = sp.Rational(1, 10**6)
    radius = sp.Rational(1, 10**4)
    widths = []
    for control in (b - 2 * step, b + 2 * step):
        polys = [sectors[label].eval(B, control) for label in order]
        roots = []
        for left, right in pairwise(polys):
            resultant = sp.Poly(left.resultant(right), A)
            require(not resultant.is_zero, "Persistent degeneracy")
            hits = resultant.intervals(
                inf=a - radius, sup=a + radius, eps=sp.Rational(1, 10**14)
            )
            require(len(hits) == 1 and hits[0][1] == 1, "Expected one simple crossing")
            lo, hi = hits[0][0]
            roots.append((lo / 2, hi / 2))
        (x0, x1), (y0, y1) = roots
        widths.append((y0 - x1, y1 - x0))
    (u0, u1), (v0, v1) = widths
    lo, hi = (v0 - u1) / (2 * step), (v1 - u0) / (2 * step)
    tolerance = sp.Rational(1, 2 * 10**6)
    require(abs(lo - estimate) < tolerance and abs(hi - estimate) < tolerance, "Rate")
    print(f"Signed width central difference for {order} rounds to {float(estimate):+.6f}.")


def main():
    sectors = pauli_polynomials()
    crosscut(sectors, 2, 38, [(ODD, ODD)])
    crosscut(
        sectors, 3, 25, [(TRIPLET, ODD), (TRIPLET, EVEN)],
        (sp.Rational(554487, 476449), sp.Rational(721285, 619772)),
    )
    crosscut(
        sectors, 4, 33, [(ODD, ODD), (EVEN, EVEN)],
        (sp.Rational(1201332, 1010209), sp.Rational(177469, 149235)),
    )
    opening_rate(
        sectors, 34467724645, 10474220630, (TRIPLET, EVEN, ODD), sp.Rational("4.619664")
    )
    opening_rate(
        sectors, 19593327441, 38494429313, (ODD, TRIPLET, EVEN), sp.Rational("-0.932221")
    )


if __name__ == "__main__":
    main()
