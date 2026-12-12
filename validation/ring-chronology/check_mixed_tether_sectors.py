"""Exact certificates for every n >= 21 in the two-setting carbon model.

A sector is a palindrome of regular links. Its complete end motion can
coincide with that of another sector of a different length. Three motions
suffice: a straight translation, a 120-degree and a 72-degree turn. The
construction and the reduction of all contact tests to triples of sectors
are proved in the tetrahedral tethers note (docs/research-notes/tetrahedral-tethers-note.pdf).

Uses standard-library interval arithmetic from check_tether_existence and
the link, frame and carbon primitives of check_palindromic_tethers.
"""

from fractions import Fraction
from itertools import combinations, product

from check_palindromic_tethers import (
    HALF_DOUBLE,
    IDENTITY,
    ORIGIN,
    add,
    carbon_sites,
    link,
    lower_distance_sq,
    multiply,
    rotate,
    scale,
    transformed,
)
from check_tether_existence import (
    ONE,
    SCALE,
    SIZE,
    ZERO,
    Interval,
    Jet,
    constant,
    dot,
    inverse_midpoint,
    tile,
)

# Key = (k, length), with k=0 denoting a straight sector. Each value
# gives the first half of the palindrome, including any central link,
# in units of 10^-13, then four zero-based indices allowed to move.
CENTRES = {
    (0, 7): (
        (3253627440871, 2670988793414, -5214856416497, 4804082615494),
        (0, 1, 2, 3),
    ),
    (0, 12): (
        (
            2687193266409,
            -4603798980674,
            6894690572050,
            5700386371791,
            -3240834833936,
            -5152485927238,
        ),
        (0, 1, 2, 3),
    ),
    (3, 7): (
        (2893648682161, 111938643429, 7004782916887, -5403429459875),
        (0, 1, 2, 3),
    ),
    (3, 8): (
        (-2005598195732, 6140898757111, 5955584341480, -3139016656791),
        (0, 1, 2, 3),
    ),
    (3, 11): (
        (
            -4884954337204,
            5663665828047,
            5285383159748,
            6376649993965,
            -4161342703299,
            -2995427021941,
        ),
        (0, 1, 2, 4),
    ),
    (3, 12): (
        (
            -6298627561359,
            5790379531225,
            6360518144972,
            2054143499423,
            5808577710346,
            -6191735064284,
        ),
        (2, 3, 4, 5),
    ),
    (5, 7): (
        (1868386096699, 2934619264031, 4521755037511, -6653627912414),
        (0, 1, 2, 3),
    ),
    (5, 8): (
        (4323935177712, 534746192702, -5579001824190, 6643242136807),
        (0, 1, 2, 3),
    ),
    (5, 12): (
        (
            -5201397343845,
            6400287275025,
            2879721961996,
            7002727692847,
            -3393983129089,
            -3112850446860,
        ),
        (1, 2, 3, 5),
    ),
    (5, 13): (
        (
            -3849002388014,
            7035111260912,
            217685664839,
            5535061800030,
            5213960090291,
            -6370050491340,
            -5234618703736,
        ),
        (1, 2, 3, 4),
    ),
}
RADIUS = Fraction(1, 10**10)
RHO = {0: Fraction(67, 5), 3: Fraction(48, 5), 5: Fraction(12)}
SINE = {
    0: constant(0),
    3: constant(Fraction(3, 4)).sqrt(),
    5: ((constant(5) - constant(5).sqrt()) / constant(8)).sqrt(),
}


def variable(bounds, j):
    return Jet(bounds, tuple(ONE if i == j else ZERO for i in range(SIZE)))


def equations(key, hs, free):
    k, length = key
    zero, one = constant(0), constant(1)
    d, normal = (zero, zero, zero), (zero, zero, one)
    for i in reversed(range(len(hs))):
        h = variable(hs[i], free.index(i)) if i in free else Jet(hs[i])
        matrix, step = tile(h, 1)
        # Use midpoint origins in both frames, exactly as in link().
        forward = tuple(row[0] for row in matrix)
        t = add(step, scale(add(forward, (-one, zero, zero)), Jet(HALF_DOUBLE)))
        if length % 2 and i == length // 2:
            c = matrix[1][1]
            g = (one - h * h).sqrt()
            v = ((one + c) / constant(2)).sqrt()
            normal = (h * v, -((one - c) / constant(2)).sqrt(), g * v)
            d = scale(t, constant(Fraction(1, 2)))
        else:
            normal = tuple(dot(row, normal, zero) for row in matrix)
            d = add(t, tuple(dot(row, d, zero) for row in matrix))
    assert normal[1].value.hi < 0
    p = SINE[k]
    ax, az = constant(Fraction(4, 5)), constant(Fraction(-3, 5))
    projection = (one - p * p).sqrt() * (ax * d[0] + az * d[2]) + p * d[1]
    # Append two trivial identity rows to use the six-variable inverse.
    return (
        normal[0] - p * ax,
        normal[2] - p * az,
        projection - constant(RHO[k]),
        ax * d[2] - az * d[0],
        variable(ZERO, 4),
        variable(ZERO, 5),
    )


def certify(key):
    values, free = CENTRES[key]
    assert len(values) == (key[1] + 1) // 2 and len(set(free)) == len(free) == 4
    assert 0 <= min(free) <= max(free) < len(values)
    centre, box = [], []
    for i, x in enumerate(values):
        value = Fraction(x, 10**13)
        r = RADIUS if i in free else 0
        centre.append(Interval.enclose(value))
        box.append(
            Interval(Interval.enclose(value - r).lo, Interval.enclose(value + r).hi)
        )
    f = equations(key, centre, free)
    columns = tuple(zip(*(q.grad for q in equations(key, box, free)), strict=True))
    inverse = inverse_midpoint(f)
    correction = max(
        dot(row, [q.value for q in f], ZERO).magnitude() for row in inverse
    )
    slope = max(
        sum(
            ((ONE if i == j else ZERO) - dot(row, col, ZERO)).magnitude()
            for j, col in enumerate(columns)
        )
        for i, row in enumerate(inverse)
    )
    assert correction / RADIUS + slope < Fraction(1, 100), (key, correction, slope)
    half = [link(h) for h in box]
    links = half + half[: key[1] // 2][::-1]
    links[-1] = transformed(links[-1], seam=True)
    return links


def trace(links, reverse=False):
    """All poses, with the initial or final frame chosen as origin."""
    frame, position = IDENTITY, ORIGIN
    poses = [(frame, position)]
    for motion in reversed(links) if reverse else links:
        matrix, t = transformed(motion, reverse=reverse)
        position = add(position, rotate(frame, t))
        frame = multiply(frame, matrix)
        poses.append((frame, position))
    return poses[::-1] if reverse else poses


def check_radius(key, forward, backward):
    k, length = key
    limit = Fraction(35, 2) if k == 5 else Fraction(18)
    for i in range(length):
        pose = forward[i] if i <= length // 2 else backward[i]
        for _, position in carbon_sites(pose):
            assert sum(x.magnitude() ** 2 for x in position) < limit**2, (key, i)


def check_pair(left, right, gap):
    # Carbon positions lie within 2 Å of their alkene midpoint.
    if lower_distance_sq(left[1], right[1]) > (8 * SCALE) ** 2:
        return
    for (i, a), (j, b) in product(carbon_sites(left), carbon_sites(right)):
        bonds = 4 * gap + j - i
        if bonds >= 3:
            distance = 5 if bonds == 3 else 7
            assert 4 * lower_distance_sq(a, b) > (distance * SCALE) ** 2, (gap, i, j)


def check_neighbours(keys, forward, backward):
    for a in keys:
        for i, j in combinations(range(a[1]), 2):
            check_pair(forward[a][i], forward[a][j], j - i)
    # One boundary between the two axes. Use the frame shared at the seam.
    for a, b in product(keys, repeat=2):
        for i, j in product(range(a[1]), range(b[1])):
            check_pair(backward[a][i], forward[b][j], a[1] - i + j)
    # With two boundaries, only the suffix of the first sector and the
    # prefix of the third can be assigned to neighbouring vertices.
    for b, c in product(keys, repeat=2):
        frame, position = forward[b][-1]
        for j in range(c[1] // 2 + 1):
            m, step = forward[c][j]
            right = multiply(frame, m), add(position, rotate(frame, step))
            for a in keys:
                for i in range(a[1] // 2 + 1, a[1]):
                    check_pair(backward[a][i], right, a[1] - i + b[1] + j)


def check_counts():
    lengths = {k: {n for t, n in CENTRES if t == k} for k in RHO}
    assert lengths[0] == {7, 12}
    for k, low, high in ((3, 21, 36), (5, 35, 65)):
        sums = {sum(seq) for seq in product(lengths[k], repeat=k)}
        assert sums == set(range(low, high + 1))
    # Inserting 6t straight sectors gives [21+42t, 36+72t]. The first
    # overlaps the pentagon interval, and consecutive intervals overlap
    # from t=1 onwards since 36+72t >= 21+42(t+1).
    assert 21 + 42 <= 65 and 36 + 72 >= 21 + 2 * 42


def main():
    check_counts()
    forward, backward = {}, {}
    for key in CENTRES:
        links = certify(key)
        forward[key], backward[key] = trace(links), trace(links, reverse=True)
        check_radius(key, forward[key], backward[key])
    for kinds in ((0, 3), (5,)):
        keys = [key for key in CENTRES if key[0] in kinds]
        check_neighbours(keys, forward, backward)
        print(
            f"Verified {len(keys)} sector motions and {len(keys) ** 3} local triples."
        )
    print(
        "Every n ≥ 21: odd transport and carbon distances >2.50 Å at three bonds, >3.50 Å at four or more."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to replay this certificate.")
    main()
