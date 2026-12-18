"""Certify two spin returns on the same eight-site antiferromagnet.

Run python3 -B validation/check_spin_symmetry_return.py with SymPy.

H = sum J_ij S_i · S_j at zero field with S_i = σ_i/2. Take the unit
eight-cycle on Z/8, J_02 = J_06 = 2, J_26 = k and J_35 = t. Sweep
1 ≤ t ≤ 2 at k = 1/2 and k = 1. The graph has just one nonidentity site
symmetry, i ↦ -i. It remains a symmetry for every tested coupling.

The calculation is exact on the whole closed interval. In each (spin, parity)
sector the characteristic polynomial counts multiplets once. Its roots are
real because H is Hermitian. No sector discriminant vanishes on the sweep,
so individual sector energies are locally analytic. The resultant of two
monic sector polynomials is a signed product of all cross-sector energy
differences. Each of its isolated zeros is simple here, and isolators for
different pairs are disjoint. Consequently each event exchanges exactly two
levels. There are no tangencies or triple ties. Comparing sector minima in
the open cells therefore finds every change, including the crossing of two
lowest singlets while another spin wins. Magnetic multiplicity 2S+1 is
restored when counting physical states.

This is a computational certificate for two Hamiltonians, separate from the
general Lean proof. Only decimal display uses floating point.
"""

from itertools import combinations, pairwise, permutations

import sympy as sp

# X = 8E and A = 2t give integer polynomials at both values of k.
X, A = sp.symbols("X A")
REFLECTION = tuple((-i) % 8 for i in range(8))
ODD = (0, -1)
EVEN = (0, 1)
TRIPLET = (1, 1)
ROOT_WIDTH = sp.Rational(1, 10**11)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def edges(k2):
    """Return (site, site, 2J) with doubled control k2 = 2k."""
    cycle = [(i, (i + 1) % 8, 2) for i in range(8)]
    return cycle + [(0, 2, 4), (0, 6, 4), (2, 6, k2), (3, 5, A)]


def check_symmetry():
    """Every symmetry preserves the unweighted graph since all weights are positive."""
    support = {tuple(sorted((i, j))) for i, j, _ in edges(1)}
    group = [
        p
        for p in permutations(range(8))
        if all(tuple(sorted((p[i], p[j]))) in support for i, j in support)
    ]
    require(group == [tuple(range(8)), REFLECTION], "Unexpected site symmetry")
    for k2 in (1, 2):
        weights = {tuple(sorted((i, j))): w for i, j, w in edges(k2)}
        for (i, j), w in weights.items():
            image = tuple(sorted((REFLECTION[i], REFLECTION[j])))
            require(weights[image] == w, "Reflection breaks an exchange class")


def projection(m, k2):
    """Construct 8H at M=m with one bit per down spin and reflect its basis."""
    rows = {
        sum(1 << i for i in down): row
        for row, down in enumerate(combinations(range(8), 4 - m))
    }
    h = sp.zeros(len(rows))
    reflection = []
    for bits, col in rows.items():
        image = sum(1 << j for i, j in enumerate(REFLECTION) if bits & (1 << i))
        reflection.append(rows[image])
        for i, j, w in edges(k2):
            if ((bits >> i) ^ (bits >> j)) & 1:
                h[col, col] -= w
                h[rows[bits ^ (1 << i) ^ (1 << j)], col] += 2 * w
            else:
                h[col, col] += w
    require(h == h.T == h.extract(reflection, reflection), "Invalid exchange matrix")
    return h, reflection


def projected_charpoly(h, reflection, parity):
    """Compress to columns |i> + parity |r(i)> with singleton orbits only at +."""
    reps = [i for i, j in enumerate(reflection) if i < j or (i == j and parity == 1)]
    if not reps:
        return sp.Poly(1, X, A)
    cols = [
        h[:, i] if i == reflection[i] else h[:, i] + parity * h[:, reflection[i]]
        for i in reps
    ]
    block = sp.Matrix.hstack(*cols).extract(reps, range(len(reps)))
    return sp.Poly(block.charpoly(X).as_expr(), X, A)


def sector_polynomials(k2):
    """Cancel the higher spins using the same parity at successive M."""
    above = {p: sp.Poly(1, X, A) for p in (-1, 1)}
    sectors = {}
    for m in range(4, -1, -1):
        h, reflection = projection(m, k2)
        for p in (-1, 1):
            current = projected_charpoly(h, reflection, p)
            # Each spin S ≥ m occurs once at M=m per multiplet. Site
            # reflection commutes with spin raising, so its parity is unchanged.
            poly = current.exquo(above[p])
            if poly.degree(X):
                sectors[m, p] = poly
            above[p] = current
        require(sum(f.degree(X) for f in above.values()) == h.rows, "Lost states")
    total = sum((2 * s + 1) * f.degree(X) for (s, _), f in sectors.items())
    require(total == 256, "Incorrect physical dimension")
    return sectors


def isolate(poly):
    require(not poly.is_zero, "Persistent degeneracy requires separate treatment")
    return poly.intervals(inf=2, sup=4, eps=ROOT_WIDTH)


def events(sectors):
    """Isolate every multiplet collision, including ones above the ground."""
    for label, poly in sectors.items():
        require(
            not isolate(sp.Poly(poly.discriminant(), A)), f"Repeated root in {label}"
        )
    found = []
    for i, j in combinations(sectors, 2):
        resultant = sp.Poly(sectors[i].resultant(sectors[j]), A)
        for (lo, hi), multiplicity in isolate(resultant):
            require(multiplicity == 1, f"Nonsimple collision between {i} and {j}")
            require(2 < lo <= hi < 4, "Endpoint collision")
            found.append((lo, hi, frozenset((i, j))))
    found.sort()
    for left, right in pairwise(found):
        require(left[1] < right[0], "Overlapping event isolators")
    return found


def minima(sectors, a):
    """Return the winning sector and the lowest singlet label separately."""
    energy = {}
    for label, poly in sectors.items():
        f = poly.eval(A, a)
        roots = f.intervals(eps=sp.Rational(1, 10**6))
        require(len(roots) == f.degree(), "Missing real or nonsimple sector roots")
        energy[label] = roots[0][0]

    def lowest(labels):
        winner = min(labels, key=energy.get)
        for other in labels:
            if other != winner:
                require(
                    energy[winner][1] < energy[other][0], f"Cannot order levels at {a}"
                )
        return winner

    return lowest(energy), lowest((ODD, EVEN))


def sample(lo, hi):
    """Prefer a small denominator, retaining a guaranteed exact fallback."""
    midpoint = (lo + hi) / 2
    candidate = midpoint.limit_denominator(10**6)
    return candidate if lo < candidate < hi else midpoint


def check(k2, counts, expected):
    sectors = sector_polynomials(k2)
    isolated = events(sectors)
    opposite = sum(pair == {ODD, EVEN} for _, _, pair in isolated)
    require((len(isolated), opposite) == counts, "Unexpected collision counts")
    print(
        f"k={sp.Rational(k2, 2)}. {len(isolated)} collisions, {opposite} between singlets."
    )
    cuts = [sp.Integer(2)] + [hi for _, hi, _ in isolated]
    ends = [lo for lo, _, _ in isolated] + [sp.Integer(4)]
    cells = [minima(sectors, sample(x, y)) for x, y in zip(cuts, ends, strict=True)]
    path = [cells[0]]
    for (lo, hi, pair), old, new in zip(isolated, cells[:-1], cells[1:], strict=True):
        if old == new:
            continue
        for before, after in zip(old, new, strict=True):
            if before != after:
                require({before, after} == pair, "Unexpected crossing pair")
        print(f"  t in [{lo / 2}, {hi / 2}] (≈{float((lo + hi) / 4):.10f})")
        print(f"  (winner, lowest singlet) {old} → {new}")
        path.append(new)
    require(path == expected, "Unexpected ordering of the branches")
    at_points = [minima(sectors, sp.Integer(a))[0] for a in (2, 3, 4)]
    require(at_points == [ODD, TRIPLET, expected[-1][0]], "Wrong sample sectors")
    print(f"  (spin, parity) at t=1, 3/2, 2 is {at_points}")


def main():
    check_symmetry()
    check(1, (69, 1), [(ODD, ODD), (TRIPLET, ODD), (ODD, ODD)])
    check(2, (86, 5), [(ODD, ODD), (TRIPLET, ODD), (TRIPLET, EVEN), (EVEN, EVEN)])
    print("Both eight-spin sweeps verified.")


if __name__ == "__main__":
    main()
