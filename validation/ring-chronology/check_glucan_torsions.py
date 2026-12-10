"""Certify collision-free single-linkage rotations in explicit-H glucan coordinates.

All acceptance decisions use integers, including signs evaluated at quadratic
irrationals. Step counts refer to continuous 30-degree arcs. The two fragments
remain rigid. At a shared axial height the two perpendicular radial vectors
vary affinely. Their squared radii must agree at a collision, yielding a
quadratic in height. For every root in the shared interval, dot and oriented
cross products give the angular bin in which contact occurs. The nearest
forbidden bin in each direction certifies a continuous arc. Perpendicular
segments and coincident radial functions require additional cases and are
explicitly rejected if encountered on a nondegenerate shared interval.
This is a zero-thickness bond test without torsional energies.
"""

import json
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/glucan-ring-motion"


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def cross(a, b):
    x, y, z = a
    u, v, w = b
    return (y * w - z * v, z * u - x * w, x * v - y * u)


def sign(a):
    return (a > 0) - (a < 0)


def radical_sign(a, b, rad):
    """Sign of a+b*sqrt(rad), with rad >= 0."""
    if not rad or not b:
        return sign(a)
    if not a or sign(a) == sign(b):
        return sign(b)
    return sign(a) * sign(a * a - b * b * rad)


def evaluate(poly, root):
    """Exact sign at (p+s*sqrt(r))/d, with d positive, via scaled Horner."""
    p, s, r, d = root
    a, b, denom = 0, 0, 1
    for c in reversed(poly):
        a, b = a * p + b * s * r + c * denom, a * s + b * p
        denom *= d
    return radical_sign(a, b, r)


def roots(coeffs):
    c, b, a = coeffs
    if not a:
        assert c or b, "coincident radial functions need a continuum-case test"
        return [(-c * sign(b), 0, 0, abs(b))] if b else []
    if a < 0:
        c, b, a = -c, -b, -a
    r = b * b - 4 * a * c
    if r < 0:
        return []
    z = isqrt(r)
    if z * z == r:
        return [(p, 0, 0, 2 * a) for p in sorted({-b - z, -b + z})]
    return [(-b, s, r, 2 * a) for s in (-1, 1)]


def coords(record):
    lines = record.read_text().splitlines()
    n, m = int(lines[3][:3]), int(lines[3][3:6])
    xyz = []
    for row in lines[4 : 4 + n]:
        q = [10000 * Fraction(row[k : k + 10].strip()) for k in (0, 10, 20)]
        assert all(x.denominator == 1 for x in q)
        xyz.append(tuple(x.numerator for x in q))
    els = [row[31:34].strip() for row in lines[4 : 4 + n]]
    es = []
    for row in lines[4 + n : 4 + n + m]:
        assert int(row[6:9]) == 1
        es.append((int(row[:3]) - 1, int(row[3:6]) - 1))
    return xyz, els, es


def initial_checks(xyz, els, edges, adj):
    assert len(set(xyz)) == len(xyz)
    for (i, j), (k, l) in combinations(edges, 2):
        a, b, c, d = xyz[i], xyz[j], xyz[k], xyz[l]
        common = {i, j} & {k, l}
        if common:
            origin = common.pop()
            u = sub(xyz[j if i == origin else i], xyz[origin])
            v = sub(xyz[l if k == origin else k], xyz[origin])
            assert any(cross(u, v)) or dot(u, v) < 0
        else:
            u, v, t = sub(b, a), sub(d, c), sub(c, a)
            norm = cross(u, v)
            if dot(norm, t):
                continue
            if any(norm):
                den = dot(norm, norm)
                x, y = dot(cross(t, v), norm), dot(cross(t, u), norm)
                assert not (0 <= x <= den and 0 <= y <= den)
            elif not any(cross(t, u)):
                axis = next(z for z, x in enumerate(u) if x)
                l1, r1 = sorted((a[axis], b[axis]))
                l2, r2 = sorted((c[axis], d[axis]))
                assert r1 < l2 or r2 < l1
    centres = 0
    for i, neighbours in enumerate(adj):
        if els[i] != "C":
            continue
        assert len(neighbours) == 4
        n = [sub(xyz[j], xyz[i]) for j in sorted(neighbours)]
        coeff = [
            (-1) ** k * dot(a, cross(b, c))
            for k in range(4)
            for a, b, c in [[*n[:k], *n[k + 1 :]]]
        ]
        assert min(coeff) > 0 or max(coeff) < 0
        centres += 1
    return centres


def poly_dot(a, b):
    a0, da = a
    b0, db = b
    return dot(a0, b0), dot(a0, db) + dot(da, b0), dot(da, db)


def sdiff(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def squared_poly(q):
    return tuple(
        sum(x * y for i, x in enumerate(q) for j, y in enumerate(q) if i + j == k)
        for k in range(5)
    )


def angular_bin(uf, vm, axis, r):
    """An even bin is exactly 30*k degrees, an odd bin is strictly between them."""
    norm = poly_dot(uf, uf)
    assert evaluate(norm, r) > 0, "both segments meet on the rotation axis"
    d = poly_dot(uf, vm)
    u, du = uf
    v, dv = vm
    sine = (
        dot(axis, cross(v, u)),
        dot(axis, cross(v, du)) + dot(axis, cross(dv, u)),
        dot(axis, cross(dv, du)),
    )
    sn, cs = evaluate(sine, r), evaluate(d, r)
    if not sn:
        assert cs
        return 0 if cs > 0 else 12
    if not cs:
        acute = 6
    else:
        a = evaluate(
            tuple(
                4 * x - 3 * y
                for x, y in zip(squared_poly(d), squared_poly(norm), strict=True)
            ),
            r,
        )
        b = evaluate(tuple(2 * cs * x - y for x, y in zip(d, norm, strict=True)), r)
        acute = 1 if a > 0 else 2 if not a else 3 if b > 0 else 4 if not b else 5
    amt = acute if cs >= 0 else 12 - acute
    return amt if sn > 0 else 24 - amt


def arithmetic_controls():
    """Known rational and irrational height roots and exact directional collisions."""
    origin = (0, 0, 0)
    axis = (0, 0, 1)
    fixed = ((2, 0, 0), origin)
    moving = ((0, -1, 0), (0, -2, 0))
    # One contact at height 1/2, after a positive quarter turn from -y to +x.
    radial_diff = sdiff(poly_dot(fixed, fixed), poly_dot(moving, moving))
    assert radial_diff == (3, -4, -4)
    interior = [
        r
        for r in roots(radial_diff)
        if evaluate((0, 1), r) >= 0 and evaluate((1, -1), r) >= 0
    ]
    assert len(interior) == 1 and evaluate((-1, 2), interior[0]) == 0
    assert angular_bin(fixed, moving, axis, interior[0]) == 6
    assert angular_bin(moving, fixed, axis, interior[0]) == 18
    r = (0, 0, 0, 1)
    # 60 and 300 degrees exactly, then an angle strictly between 30 and 60.
    axis3, u, v = (1, 1, 1), ((1, -1, 0), origin), ((1, 0, -1), origin)
    assert angular_bin(u, v, axis3, r) == 20 and angular_bin(v, u, axis3, r) == 4
    assert angular_bin(((5, 0, 0), origin), ((4, -3, 0), origin), axis, r) == 3
    irr = roots((-1, 0, 2))
    assert [evaluate((0, 1), x) for x in irr] == [-1, 1]
    assert all(evaluate((-1, 0, 2), x) == 0 for x in irr)
    assert evaluate((-7, 10), irr[1]) > 0 and evaluate((-71, 100), irr[1]) < 0


def polypoint(e, lo, hi, scale):
    """Denominator-cleared U(lo+t*(hi-lo)), for t in [0,1]."""
    l, h, p, q = e
    return (
        tuple(scale * ((h - lo) * a + (lo - l) * b) for a, b in zip(p, q, strict=True)),
        tuple(scale * (hi - lo) * (b - a) for a, b in zip(p, q, strict=True)),
    )


def axis_and_fragment(xyz, adj, i, j):
    # Separate on i->j and rotate the donor-side fragment j about that axis.
    # The glycosidic oxygen can be its proximal or distal endpoint.
    displacement = sub(xyz[j], xyz[i])
    divider = gcd(*displacement)
    axis = tuple(x // divider for x in displacement)
    moving = {j}
    stack = [j]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if (u == j and v == i) or v in moving:
                continue
            moving.add(v)
            stack.append(v)
    assert i not in moving
    return axis, moving


def linkage(xyz, edges, adj, i, j):
    axis, moving = axis_and_fragment(xyz, adj, i, j)
    heights = [dot(axis, sub(p, xyz[i])) for p in xyz]
    radial = [cross(axis, sub(p, xyz[i])) for p in xyz]
    sides = [[], []]
    for u, v in edges:
        if {u, v} == {i, j}:
            continue
        assert (u in moving) == (v in moving)
        if heights[u] > heights[v]:
            u, v = v, u
        assert heights[u] < heights[v], (
            "perpendicular segment outside this fixture method"
        )
        sides[u in moving].append((heights[u], heights[v], radial[u], radial[v]))
    assert sum(map(len, sides)) + 1 == len(edges)
    hits = []
    for f in sides[0]:
        for m in sides[1]:
            lo = max(f[0], m[0])
            hi = min(f[1], m[1])
            if lo > hi:
                continue
            u = polypoint(f, lo, hi, m[1] - m[0])
            v = polypoint(m, lo, hi, f[1] - f[0])
            diff = sdiff(poly_dot(u, u), poly_dot(v, v))
            if hi == lo:
                cand = [(0, 0, 0, 1)] if not diff[0] else []
            else:
                cand = roots(diff)
            for r in cand:
                if evaluate((0, 1), r) >= 0 and evaluate((1, -1), r) >= 0:
                    hits.append(angular_bin(u, v, axis, r))
    assert 0 not in hits
    if not hits:
        return (360, 360, len(sides[0]) * len(sides[1]), 0)
    return (
        30 * ((min(hits) - 1) // 2),
        30 * ((24 - max(hits) - 1) // 2),
        len(sides[0]) * len(sides[1]),
        len(hits),
    )


def near_sixty_rotation(xyz, adj, i, j, direction, *, cayley=None):
    """Apply an exact rational rotation of absolute angle in (59.9,60) degrees.

    Unit conversion returned is the factor by which the common integer grid
    scale has changed. Cayley parameter n/h multiplies the primitive axis.
    """
    k, moving = axis_and_fragment(xyz, adj, i, j)
    ss = dot(k, k)
    if cayley is None:
        n = 1000
        h = isqrt(3 * n * n * ss) + 1
    else:
        n, h = cayley
    num, den = h * h - n * n * ss, h * h + n * n * ss
    assert 2 * num > den and 1000 * num < 501 * den
    out = []
    for atom, p in enumerate(xyz):
        if atom not in moving:
            out.append(tuple(den * x for x in p))
            continue
        d = sub(p, xyz[i])
        t = cross(k, d)
        kdot = dot(k, d)
        out.append(
            tuple(
                a * den + num * x + 2 * direction * h * n * v + 2 * n * n * kdot * b
                for a, x, v, b in zip(xyz[i], d, t, k, strict=True)
            )
        )
    g = gcd(*(gcd(*p) for p in out))
    return [tuple(x // g for x in p) for p in out], Fraction(den, g)


# Each pair below gives the child residue (sign gives rotation direction) and
# the first atom of the directed axis, both one-based. Last four values give
# strict lower distance bounds in hundredths of an angstrom for H-H, H-heavy,
# heavy-heavy and heavy-heavy separated by at least four bonds, respectively.
CLEARANCE_ROUTES = {
    "linear-12": (
        [
            (4, 41),
            (2, 19),
            (-3, 30),
            (8, 69),
            (5, 52),
            (-6, 63),
            (-9, 96),
            (12, 129),
            (11, 118),
            (-10, 107),
            (-7, 74),
        ],
        (163, 162, 227, 261),
    ),
    "branched-12": (
        [
            (-6, 62),
            (8, 84),
            (5, 36),
            (9, 34),
            (2, 19),
            (3, 30),
            (11, 118),
            (10, 107),
            (4, 25),
            (-12, 129),
            (-7, 73),
        ],
        (175, 171, 228, 252),
    ),
    "linear-12-b": (
        [
            (3, 30),
            (-2, 19),
            (-12, 113),
            (11, 118),
            (-7, 58),
            (4, 41),
            (-5, 52),
            (-10, 91),
            (-6, 63),
            (-8, 69),
            (9, 80),
        ],
        (148, 159, 225, 259),
    ),
    "branched-12-b": (
        [
            (-7, 57),
            (11, 118),
            (5, 36),
            (-2, 19),
            (-12, 129),
            (10, 107),
            (-9, 34),
            (6, 62),
            (-3, 30),
            (4, 25),
            (8, 84),
        ],
        (142, 162, 229, 239),
    ),
}


def clearance_pairs(xyz, els, adj, bounds):
    """All distinct nonbonded atom pairs, with short covalent distances identified."""
    hh, hx, xx, remote_xx = bounds
    pairs = []
    for i, p in enumerate(xyz):
        near = {i}
        for _ in range(3):
            near |= {j for k in near for j in adj[k]}
        for j in range(i + 1, len(xyz)):
            if j in adj[i]:
                continue
            nh = int(els[i] == "H") + int(els[j] == "H")
            lim = hh if nh == 2 else hx if nh == 1 else xx if j in near else remote_xx
            d = sub(p, xyz[j])
            bound_sq = (100 * lim) ** 2
            assert dot(d, d) > bound_sq
            pairs.append((i, j, bound_sq))
    return pairs


def positive_quadratic_on_unit_interval(a, b, c):
    """Endpoint and, when interior, vertex tests for strict positivity."""
    return (
        c > 0
        and a + b + c > 0
        and (a <= 0 or not (0 < -b < 2 * a) or 4 * a * c > b * b)
    )


def metric_and_motion(start, xyz, scale, els, adj):
    # Check the complete local bond metric at every atom, including hydrogen.
    for i, neighbours in enumerate(adj):
        for j in neighbours:
            for k in neighbours:
                a, b = sub(xyz[j], xyz[i]), sub(xyz[k], xyz[i])
                u, v = sub(start[j], start[i]), sub(start[k], start[i])
                assert dot(a, b) == scale**2 * dot(u, v)
    # A lower bound on the farthest heavy-atom displacement keeping the
    # starting (and unchanged) root-fragment frame, in hundredths of an angstrom.
    max_sq = Fraction(0)
    for i, p in enumerate(xyz):
        if els[i] == "H":
            continue
        dx = tuple(Fraction(x, scale) - z for x, z in zip(p, start[i], strict=True))
        max_sq = max(max_sq, dot(dx, dx))
    centi_angstroms = isqrt(max_sq.numerator // (10000 * max_sq.denominator))
    return centi_angstroms


def protected_route(slug, xyz, els, edges, adj, link_options):
    """Check nonbonded point clearance on eleven full arcs, with exact arithmetic.

    For fixed u and moving v, measured from the same axial origin, clear the
    positive denominator of |u-R(t)v|²-L² for the Cayley rotation with
    parameter q = sign*n*t/h, 0 <= t <= 1, about the primitive vector k.
    This gives a quadratic in t, including the endpoint cases and tangencies.
    """
    route, bounds = CLEARANCE_ROUTES[slug]
    assert {abs(ch) for ch, _ in route} == set(link_options) and len(route) == len(
        link_options
    )
    pairs = clearance_pairs(xyz, els, adj, bounds)
    start, scale = xyz, Fraction(1)
    for ch, atom in route:
        ((i, j),) = [(i, j) for i, j in link_options[abs(ch)] if i + 1 == atom]
        k, moving = axis_and_fragment(xyz, adj, i, j)
        base, _ = axis_and_fragment(start, adj, i, j)
        ss, bs = dot(k, k), dot(base, base)
        # Make the same near-60-degree choice in the original local frame at
        # every joint. This keeps coordinate numerator growth roughly linear.
        ratio = Fraction(ss, bs)
        l, r = isqrt(ratio.numerator), isqrt(ratio.denominator)
        assert (l * l, r * r) == (ratio.numerator, ratio.denominator)
        cayley = Fraction(1000 * r, (isqrt(3 * 1000**2 * bs) + 1) * l)
        n, h = cayley.numerator, cayley.denominator
        s = sign(ch)
        pa, na, _, _ = linkage(xyz, edges, adj, i, j)
        assert (pa if s > 0 else na) >= 60
        d = [sub(x, xyz[i]) for x in xyz]
        d2 = [dot(x, x) for x in d]
        axial = [dot(k, x) for x in d]
        tang = [cross(k, x) for x in d]
        g = scale.denominator**2
        limits = {z: z * scale.numerator**2 for _, _, z in pairs}
        for fixed, mobile, z in pairs:
            if (fixed in moving) == (mobile in moving):
                continue
            if fixed in moving:
                fixed, mobile = mobile, fixed
            uv = 2 * dot(d[fixed], d[mobile]) * g
            v2 = (d2[fixed] + d2[mobile]) * g - limits[z]
            a = n * n * (ss * (v2 + uv) - 4 * g * axial[fixed] * axial[mobile])
            b = -4 * s * n * h * g * dot(d[fixed], tang[mobile])
            c = h * h * (v2 - uv)
            assert positive_quadratic_on_unit_interval(a, b, c), (
                slug,
                ch,
                fixed,
                mobile,
            )
        xyz, factor = near_sixty_rotation(xyz, adj, i, j, s, cayley=(n, h))
        scale *= factor
    assert initial_checks(xyz, els, edges, adj) == 72
    dist = metric_and_motion(start, xyz, scale, els, adj)
    reported = {
        "linear-12": 2768,
        "branched-12": 3515,
        "linear-12-b": 3622,
        "branched-12-b": 3736,
    }
    assert dist >= reported[slug] and len(pairs) == 32119
    print(
        "Protected route maximum heavy-atom displacement (lower bound in 0.01 angstroms):",
        dist,
    )
    print(
        "Separate 11-step route with continuous nonbonded atom clearance (0.01 Å), H-H, H-heavy, heavy-heavy, heavy-heavy ≥4 bonds:",
        bounds,
        "over",
        len(pairs),
        "nonbonded atom pairs",
    )


def sequential(slug, xyz, els, edges, adj, link_options):
    """One concatenated motion changes one torsion on every distinct linkage."""
    start = xyz
    scale = Fraction(1)
    children = list(reversed(range(2, len(link_options) + 2)))
    if slug == "branched-12":
        # Swing the other arm before the branch, making room for its rotation.
        children.remove(9)
        children.insert(children.index(4), 9)
    moves = []
    for child in children:
        candidates = []
        for i, j in link_options[child]:
            plus, minus, _, _ = linkage(xyz, edges, adj, i, j)
            candidates.extend([(plus, 1, i, j), (minus, -1, i, j)])
        safe, direction, i, j = max(candidates)
        assert safe >= 60
        xyz, factor = near_sixty_rotation(xyz, adj, i, j, direction)
        scale *= factor
        moves.append((child, i + 1, j + 1, direction, safe))
    assert len({r[0] for r in moves}) == 11
    assert initial_checks(xyz, els, edges, adj) == 72
    centi_angstroms = metric_and_motion(start, xyz, scale, els, adj)
    print(
        "Sequential route (one-based child residue, axis atoms, direction, certified angular clearance):",
        moves,
    )
    print(
        "Maximum heavy-atom displacement (lower bound in 0.01 angstroms):",
        centi_angstroms,
    )
    return moves, centi_angstroms


def run(slug):
    xyz, els, edges = coords(DATA / (slug + ".sdf"))
    m = json.loads((DATA / (slug.removesuffix("-b") + ".json")).read_text())
    ids = {tuple(item): i for i, item in enumerate(m["residue_and_monomer_atom"])}
    adj = [set() for p in xyz]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    centres = initial_checks(xyz, els, edges, adj)
    assert (len(xyz), len(edges), centres) == (255, 266, 72)
    rows = []
    link_options = {}
    for child, (parent, pos) in enumerate(m["links"], 1):
        i = ids[(parent, {4: 2, 6: 0}[pos])]
        j = ids[(child, 7)]
        assert j in adj[i] and (els[i], els[j]) == ("C", "O")
        k = ids[(child, 5)]  # donor C1, bonded to its glycosidic oxygen
        assert k in adj[j] and els[k] == "C"
        link_options[child + 1] = ((i, j), (j, k))
        for u, v in link_options[child + 1]:
            pa, na, npairs, nhits = linkage(xyz, edges, adj, u, v)
            rows.append(
                (child + 1, parent + 1, pos, u + 1, v + 1, pa, na, npairs, nhits)
            )
    print(slug, len(xyz), "atoms", len(edges), "bonds", centres, "strict carbons")
    print(
        "child,parent,acceptor_position,axis_start,axis_end,positive_degrees,negative_magnitude_degrees,cross_pairs,radial_events"
    )
    for row in rows:
        print(",".join(map(str, row)))
    _, displacement = sequential(slug, xyz, els, edges, adj, link_options)
    protected_route(slug, xyz, els, edges, adj, link_options)
    return rows, displacement


if __name__ == "__main__":
    arithmetic_controls()
    assert positive_quadratic_on_unit_interval(4, -4, 2)
    assert not positive_quadratic_on_unit_interval(4, -4, 1)
    assert not positive_quadratic_on_unit_interval(8, -8, 1)
    assert not positive_quadratic_on_unit_interval(-4, 4, 0)
    expected = {
        "linear-12": (90, 9, 2623),
        "branched-12": (60, 6, 2366),
        "linear-12-b": (90, 5, 2985),
        "branched-12-b": (180, 8, 1824),
    }
    for slug, (minimum, full, displacement) in expected.items():
        rows, actual = run(slug)
        assert actual == displacement
        assert len(rows) == 22
        assert (
            min(
                max(*a[5:7], *b[5:7])
                for a, b in zip(rows[::2], rows[1::2], strict=True)
            )
            == minimum
        )
        assert sum(a[5] == 360 for a in rows) == full
        if slug.startswith("branched"):
            a, b = (r for r in rows if r[2] == 6)
            assert (a[5:7], b[5:7]) == (
                ((240, 0), (0, 0)) if slug == "branched-12" else ((30, 0), (300, 0))
            )
