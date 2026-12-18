"""Recover all nine two-parameter spin and parity polynomials from site cycles.

Run python3 -B validation/check_spin_cycle_moments.py with SymPy installed.

Use the unit eight-cycle with J_02 = J_06 = 2, J_26 = k and J_35 = t.
Reflection R takes i to -i modulo 8. At zero field and spin 1/2,
8 H = sum (2 J_ij) (2 P_ij - I), where P_ij exchanges sites i and j.

Powers of 8 H are computed in the integer group algebra of S8. A site
permutation fixes exactly the down-spin sets that are unions of cycles.
Subtract adjacent projection traces to count spin-S multiplets once, then
apply (I + parity R)/2 to separate reflection parity. Individual words need
not commute with R. Only the sum in each power must commute with it.

Newton identities recover the characteristic polynomial in X = 8 E for
each nonempty sector. Reconstruction uses no spin-basis matrices and no
eigenvalues. The separate comparison imports fixed-projection determinants
at six test points from check_spin_symmetry_return.py.

A second check identifies the full polynomials in both couplings. Put
A = 2t and B = 2k. Shift X to X+A+B to remove the identity contributions
on site-symmetric pairs. The coefficient matrices of A and B become
2(I-P_35) and 2(I-P_26). Each transposition commutes with R and spin.
On each sector its negative eigenspace has dimension (d - trace P)/2,
computed again by site cycles. This dimension is at most five. By column
multilinearity the shifted determinant has degree at most five separately
in A and B, since more than five columns from either coefficient matrix
are dependent. Equality at a 6 by 6 integer grid therefore identifies every
coefficient for all couplings. The comparison polynomials come from the
highest-weight calculation in check_spin_symmetry_triple.py.
"""

from itertools import permutations
from operator import itemgetter, mul

# The first eight transpositions go around the ring. The weighted chords
# follow in the same order as in weights().
BONDS = tuple((i, (i + 1) % 8) for i in range(8)) + ((0, 2), (0, 6), (2, 6), (3, 5))


def weights(k2, t2):
    """Twice each exchange, with k2 = 2k and t2 = 2t."""
    return (2,) * 8 + (4, 4, k2, t2)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def spin_characters(p):
    """Coefficient differences of the product of 1 + x^length over cycles."""
    seen = set()
    counts = [1, 0, 0, 0, 0]
    for i in range(8):
        if i in seen:
            continue
        length = 0
        while i not in seen:
            seen.add(i)
            length += 1
            i = p[i]
        # Only coefficients for 0 to 4 down spins are needed at M >= 0.
        for d in range(4, length - 1, -1):
            counts[d] += counts[d - length]
    projections = counts[::-1] + [0]  # impossible projection M=5
    return tuple(projections[s] - projections[s + 1] for s in range(5))


def right_neighbors(p, index):
    """Indices of p composed on the right with each bond transposition."""
    q = list(p)
    out = []
    for i, j in BONDS:
        q[i], q[j] = q[j], q[i]
        out.append(index[tuple(q)])
        q[i], q[j] = q[j], q[i]
    return tuple(out)


def tables():
    """Precompute the transposition walks and twice the projected characters."""
    index = {p: i for i, p in enumerate(permutations(range(8)))}
    require(index[tuple(range(8))] == 0, "Identity index")
    neighbors = [right_neighbors(p, index) for p in index]
    chars = {(s, parity): [] for s in range(5) for parity in (-1, 1)}
    for p in index:
        ordinary = spin_characters(p)
        twisted = spin_characters(tuple(-i % 8 for i in p))
        for (s, parity), row in chars.items():
            row.append(ordinary[s] + parity * twisted[s])
    return neighbors, {label: row for label, row in chars.items() if row[0]}


def newton(traces):
    """Traces include the dimension at order zero. Return descending coefficients."""
    require(len(traces) == traces[0] + 1, "Wrong number of moments")
    coeffs = [1]
    for j in range(1, len(traces)):
        numerator = -sum(coeffs[i] * traces[j - i] for i in range(j))
        coeff, remainder = divmod(numerator, j)
        require(not remainder, "Nonintegral Newton coefficient")
        coeffs.append(coeff)
    return coeffs


def reconstruct(k2, t2, gatherers, chars):
    """Integer walk coefficients aggregated by final permutation."""
    w = weights(k2, t2)
    require(len(w) == len(BONDS), "Exchange count")
    total = sum(w)
    dimensions = {label: row[0] // 2 for label, row in chars.items()}
    require(
        sum((2 * s + 1) * n for (s, _), n in dimensions.items()) == 256, "Dimension"
    )
    moments = {label: [] for label in chars}
    walk = [1] + [0] * (len(gatherers) - 1)
    largest = max(dimensions.values())
    for power in range(largest + 1):
        # The trivial representation maps each transposition to +1.
        require(sum(walk) == total**power, "Group-algebra augmentation")
        for label, row in chars.items():
            if power <= dimensions[label]:
                moment, remainder = divmod(sum(map(mul, row, walk)), 2)
                require(not remainder, "Nonintegral projected trace")
                moments[label].append(moment)
        if power < largest:
            # Transpositions are self-inverse, so incoming and outgoing
            # neighbors coincide. Each update uses the entire previous walk.
            walk = [
                2 * sum(map(mul, w, gather(walk))) - total * old
                for old, gather in zip(walk, gatherers, strict=True)
            ]
    return {label: newton(traces) for label, traces in moments.items()}


def parameter_ranks(neighbors, chars):
    """Degree limits in A and B after the energy shift, obtained from traces."""
    bonds = ((3, 5), (2, 6))
    for i, j in bonds:
        require({(-i) % 8, (-j) % 8} == {i, j}, "Bond does not commute with reflection")
    swaps = [neighbors[0][BONDS.index(bond)] for bond in bonds]
    ranks = {}
    for label, row in chars.items():
        limits = []
        for swap in swaps:
            rank, rem = divmod(row[0] - row[swap], 4)
            require(not rem and 0 <= rank <= row[0] // 2, "Transposition rank")
            limits.append(rank)
        ranks[label] = limits
    return ranks


def main():
    # The matrix-based calculations are used only for comparison.
    import sympy as sp
    from check_spin_symmetry_return import A, X, sector_polynomials
    from check_spin_symmetry_triple import B, highest_weight_polynomials

    neighbors, chars = tables()
    require(len(chars) == 9, "Sector count")
    print(f"{len(neighbors)} site permutations. Sector dimensions per magnetic copy")
    print({label: row[0] // 2 for label, row in chars.items()})
    ranks = parameter_ranks(neighbors, chars)
    gatherers = [itemgetter(*nbr) for nbr in neighbors]
    reference = highest_weight_polynomials()
    require(reference.keys() == chars.keys(), "Sector mismatch")
    for label, poly in reference.items():
        shifted = sp.Poly(poly.as_expr().subs(X, X + A + B), X, A, B)
        for parameter, limit in zip((A, B), ranks[label], strict=True):
            require(shifted.degree(parameter) <= limit <= 5, "Grid insufficient")
    for k2 in range(1, 7):
        projected = sector_polynomials(k2) if k2 <= 2 else None
        for t2 in range(1, 7):
            recovered = reconstruct(k2, t2, gatherers, chars)
            for label, coeffs in recovered.items():
                expected = reference[label].eval({A: t2, B: k2}).all_coeffs()
                require(coeffs == expected, f"Grid mismatch at {k2=}, {t2=}, {label=}")
                if projected is not None and t2 in (2, 3, 4):
                    direct = projected[label].eval(A, t2).all_coeffs()
                    require(
                        coeffs == direct,
                        f"Projection mismatch at {k2=}, {t2=}, {label=}",
                    )
        print(f"2k={k2}. Six exchange values agree across all nine sectors.")
    print("All 54 sample polynomials agree with fixed projections.")
    print("All nine bivariate characteristic polynomials agree by interpolation.")


if __name__ == "__main__":
    main()
