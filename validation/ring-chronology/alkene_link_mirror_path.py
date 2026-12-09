"""Exact isotopies from deposited heavy-atom graphs to mirror-symmetric drawings.

This verifies a geometric path on polygonal heavy-atom bonds, with no assumption of
admissible bond angles or energies. All tests cover closed intervals of path time.
"""

from decimal import Decimal
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DATA = ROOT / "docs/papers/data/alkene-linked-rings"


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def scale(s, v):
    return tuple(s * x for x in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y * w - z * v, z * u - x * w, x * v - y * u)


def read_sdf(path):
    lines = path.read_text().splitlines()
    natoms, nbonds = (int(lines[3][i : i + 3]) for i in (0, 3))
    xyz, elements, heavy = [], [], {}
    for i, line in enumerate(lines[4 : 4 + natoms]):
        element = line[31:34].strip()
        if element in ("C", "O"):
            decimal = [Decimal(line[j : j + 10]) * 10000 for j in (0, 10, 20)]
            if not all(value == int(value) for value in decimal):
                raise ValueError("expected coordinates on the deposited 10⁻⁴ Å grid")
            heavy[i] = len(xyz)
            xyz.append(tuple(map(int, decimal)))
            elements.append(element)
        elif element != "H":
            raise ValueError("unexpected element")
    bonds, double = [], []
    adj = {i: [] for i, element in enumerate(elements) if element == "C"}
    for line in lines[4 + natoms : 4 + natoms + nbonds]:
        a, b, k = (int(line[i : i + 3]) for i in (0, 3, 6))
        if a - 1 not in heavy or b - 1 not in heavy:
            continue
        a, b = heavy[a - 1], heavy[b - 1]
        bonds.append((a, b))
        if k == 2:
            double.append((a, b))
        elif k == 1 and a in adj and b in adj:
            adj[a].append(b)
            adj[b].append(a)
        else:
            raise ValueError("unexpected heavy-atom bond")
    if len(double) == 1 and elements.count("O") == 0:
        p, q = double[0]
    elif len(double) == 2 and elements.count("O") == 2:
        roots = []
        for pair in double:
            (c,) = [i for i in pair if elements[i] == "C"]
            assert sum(elements[i] == "O" for i in pair) == 1
            roots.append(c)
        p, q = roots
    else:
        raise ValueError("expected one inter-ring C=C or two cyclic ketones")
    assert all(len(v) == 2 for v in adj.values())

    def cycle(start):
        ring = [start, min(adj[start])]
        while True:
            end = next(i for i in adj[ring[-1]] if i != ring[-2])
            if end == start:
                return ring
            assert end not in ring
            ring.append(end)

    left, right = cycle(p), cycle(q)
    assert sorted(left + right) == sorted(adj)
    return xyz, bonds, (left, right)


def mid_geometry(xyz, ring, normal):
    """Common-denominator endpoint coordinates of the path to symmetry."""
    mag = dot(normal, normal)
    if not mag:
        raise ValueError("zero normal")
    perm = list(range(len(xyz)))
    for j, i in enumerate(ring):
        perm[i] = ring[-j % len(ring)]

    # R is reflection in the plane through zero normal to normal. The final
    # configuration here is Y_i = (X_i + R X_perm(i))/2. It satisfies R Y_i = Y_perm(i).
    def reflected(v):
        return sub(scale(mag, v), scale(2 * dot(normal, v), normal))

    start = [scale(2 * mag, v) for v in xyz]
    end = [add(scale(mag, v), reflected(xyz[perm[i]])) for i, v in enumerate(xyz)]
    assert all(reflected(v) == scale(mag, end[perm[i]]) for i, v in enumerate(end))
    return start, end


def strict_separates(axis, differences):
    if not any(axis):
        return False
    first = dot(axis, differences[0])
    if first == 0:
        return False
    if first > 0:
        return all(dot(axis, v) > 0 for v in differences[1:])
    return all(dot(axis, v) < 0 for v in differences[1:])


def separate_nonincident(start, end):
    """One plane normal strictly orders every endpoint of A against every endpoint of B.

    The plane offset can vary with time. The eight tested pairwise inequalities
    imply strict separation at every time because each difference is affine.
    """
    diffs = [sub(e[i], e[j]) for e in (start, end) for i in (0, 1) for j in (2, 3)]
    for k in range(3):
        if all(v[k] > 0 for v in diffs) or all(v[k] < 0 for v in diffs):
            return True
    a, b, c, d = [add(v, w) for v, w in zip(start, end, strict=True)]
    u, v = sub(b, a), sub(d, c)
    if strict_separates(cross(u, v), diffs):
        return True
    uu, vv = dot(u, u), dot(v, v)
    for x in (a, b):
        for y in (c, d):
            w = sub(x, y)
            for axis in (
                w,
                sub(scale(uu, w), scale(dot(w, u), u)),
                sub(scale(vv, w), scale(dot(w, v), v)),
            ):
                if strict_separates(axis, diffs):
                    return True
    return False


def separate_incident(start, end):
    # Order is shared vertex, other vertex of first edge, other vertex of second.
    ds = [x for h, a, b in (start, end) for x in (sub(a, h), sub(h, b))]
    u = add(ds[0], ds[2])
    w = add(ds[1], ds[3])
    # At midpoint u and w point away from the shared vertex on the first
    # ray and opposite the second ray. Seek a strictly positive dot with both.
    aa, bb, ab = dot(u, u), dot(w, w), dot(u, w)
    for axis in (add(u, w), add(scale(bb - ab, u), scale(aa - ab, w))):
        if all(dot(axis, d) > 0 for d in ds):
            return True
    return False


def verify(xyz, bonds, rings, reversed_side, normal):
    """Prove the whole motion from the input to its mirror by checking its first half."""
    ring = () if reversed_side is None else rings[reversed_side]
    start, end = mid_geometry(xyz, ring, normal)
    # The mirror together with the ring reversal is an involution on the
    # original graph. Under this involution time t and time 1-t coincide.
    perm = list(range(len(xyz)))
    for j, i in enumerate(ring):
        perm[i] = ring[-j % len(ring)]
    assert {frozenset(e) for e in bonds} == {
        frozenset((perm[a], perm[b])) for a, b in bonds
    }
    count = 0
    for e, f in combinations(bonds, 2):
        common = set(e) & set(f)
        if common:
            (h,) = common
            ids = (h, next(i for i in e if i != h), next(i for i in f if i != h))
            test = separate_incident
        else:
            ids = e + f
            test = separate_nonincident
        if not test([start[i] for i in ids], [end[i] for i in ids]):
            raise ValueError(f"no strict separation certificate for edges {e} and {f}")
        count += 1
    # Every edge belongs to an incident pair. Its separator also excludes
    # zero length for the entire interval.
    assert all(any(set(e) & set(f) for f in bonds if f != e) for e in bonds)
    return count, end


def matching(xyz, rings):
    """True/False for matched/crossed outgoing ring directions, None for degenerate."""
    left, right = rings
    p, q = xyz[left[0]], xyz[right[0]]
    axis = sub(q, p)
    signs = []
    for i, j in product((left[1], left[-1]), (right[1], right[-1])):
        u, v = sub(xyz[i], p), sub(xyz[j], q)
        value = dot(u, v) * dot(axis, axis) - dot(u, axis) * dot(v, axis)
        if not value:
            return None
        signs.append(value > 0)
    return (
        signs[0] if signs == [signs[0], not signs[0], not signs[0], signs[0]] else None
    )


def linking(xyz, rings):
    """Half the signed inter-ring crossing sum in the regular xy projection of a fixture."""

    def polygon_edges(r):
        return zip(r, r[1:] + r[:1])

    def det(a, b):
        return a[0] * b[1] - a[1] * b[0]

    total = 0
    for (i, j), (k, last) in product(*(polygon_edges(r) for r in rings)):
        a, b, c, d = (xyz[n] for n in (i, j, k, last))
        u, v, w = sub(b, a), sub(d, c), sub(c, a)
        den = det(u, v)
        if not den:
            raise ValueError("projection not regular for this fixture")
        e = 1 if den > 0 else -1
        t, s, h = e * det(w, v), e * det(w, u), e * den
        if not (0 <= t <= h and 0 <= s <= h):
            continue
        if t in (0, h) or s in (0, h):
            raise ValueError("projected endpoint crossing")
        height = h * (a[2] - c[2]) + t * u[2] - s * v[2]
        if not height:
            raise ValueError("intersecting rings")
        total += e if height > 0 else -e
    assert total % 2 == 0
    return total // 2


# Each normal is perpendicular to the plane of the certified symmetric midpoint.
# Rows give the left-only reversal and right-only reversal for a linked fixture,
# or the pointwise planar projection for a separated control.
CERTIFICATES = {
    "linked-12": ((0, (0, 1, 0)), (1, (0, 0, -1))),
    "linked-16": ((0, (0, 1, 0)), (1, (1, 0, -3))),
    "linked-20": ((0, (-1, 3, 0)), (1, (-1, 0, -3))),
    "linked-24": ((0, (-1, 3, 1)), (1, (1, -1, -5))),
    "linked-ketones-12": ((0, (1, -3, 0)), (1, (0, 0, -1))),
    "linked-ketones-16": ((0, (1, 11, 0)), (1, (1, 0, -5))),
    "free-12": ((None, (-1, -1, -1)),),
    "free-16": ((None, (-1, 0, -1)),),
    "free-20": ((None, (0, -1, -1)),),
    "free-24": ((None, (-1, 0, 1)),),
}


def reversal_word(word):
    return word[:1] + word[:0:-1]


def isotope_class(word):
    """Return canonical cycle orientation, or zero if its isotope word is reversible."""
    back = reversal_word(word)
    return (word > back) - (word < back)


def check_isotopes(n, lk):
    # One 13C on each cycle. Including the root gives two fixed sites per
    # even cycle (root and antipode). Other sites select one of the directions.
    words = [tuple(j == i for j in range(n)) for i in range(n)]
    signs = [isotope_class(w) for w in words]
    assert signs[0] == signs[n // 2] == 0 and signs.count(0) == 2
    assert all(isotope_class(reversal_word(w)) == -isotope_class(w) for w in words)
    dist = [lk * left * right for left, right in product(signs, repeat=2)]
    if lk:
        assert dist.count(1) == dist.count(-1) == (n - 2) ** 2 // 2
    else:
        assert set(dist) == {0}
    return sum(v != 0 for v in dist)


def main():
    paths, comparisons = 0, 0
    for name, certs in CERTIFICATES.items():
        xyz, bonds, rings = read_sdf(DATA / f"{name}.sdf")
        lk = linking(xyz, rings)
        assert abs(lk) == (not name.startswith("free-"))
        persistent = check_isotopes(len(rings[0]), lk)
        counts = []
        for side, normal in certs:
            count, end = verify(xyz, bonds, rings, side, normal)
            if name.startswith("linked-") and "ketones" not in name:
                assert matching(xyz, rings) is not None
                assert matching(end, rings) is None
            counts.append(count)
            comparisons += count
            paths += 1
        print(
            f"{name:18s} |L|={abs(lk)}  {len(certs)} mirror paths, {counts[0]} edge pairs each, "
            f"{persistent}/{len(rings[0]) ** 2} oriented double-label placements"
        )
    assert (paths, comparisons) == (16, 10244)
    print(
        f"{paths} complete mirror isotopies, {comparisons} exact interval certificates"
    )


if __name__ == "__main__":
    main()
