"""Exact signs and separation for closed, odd, tetrahedral 6k-axis polygons.

The first two regular link parameters vary over one square. The third is
fixed. Reversing the first three links completes the six-link sector. The
two equations in the tetrahedral tethers note (docs/research-notes/tetrahedral-tethers-note.pdf) make the next sector a rotation
through 2 pi / k with no advance along the axis of that rotation.

The integer witness table and all acceptance tests use outward rounding.
Only Python's standard library and the neighbouring interval checker are
required. The verifier checks separation over the entire parameter boxes,
including their boundaries.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import pairwise, product
from math import isqrt

from check_tether_existence import ONE, SCALE, ZERO, Interval, Jet, dot, tile

# Each row gives lower and upper bounds on sin(pi/k), the two coordinates
# of the square center, the radius and the third link parameter (all times
# 10000), followed by an integer 2x2 matrix preconditioning the equations.
BOXES = (
    (0, 1000, 3374, -839, 513, 0, 208, 121, -106, 26),
    (1000, 2000, 3442, -96, 541, 0, 206, 131, -107, 24),
    (2000, 2900, 3436, 647, 512, 0, 212, 142, -109, 22),
    (2900, 3500, 3371, 1262, 356, 0, 223, 152, -112, 21),
    (4330, 4350, 3130, 2258, 30, 0, 242, 155, -117, 23),
    (5870, 5880, 2121, 3835, 30, 0, 607, 272, -217, -4),
    (8660, 8661, 6564, 2399, 20, 3260, -125, 193, -325, 170),
)
# (k, sin(pi/k) x 10^14, x x 10^12, y x 10^12) for narrow
# certificates. These integers locate the boxes, not exact roots.
EXAMPLES = (
    (7, 43388373911756, 313020752757, 225804656803),
    (5, 58778525229247, 211681266926, 383898954594),
    (3, 86602540378444, 656389341337, 239890762884),
)
HALF_DOUBLE = Interval.enclose(Fraction(67, 100))
AXIAL = Interval.enclose(Fraction(3, 4))
HEIGHT = Interval.enclose(Fraction(27, 16)).sqrt()
ORIGIN = (ZERO, ZERO, ZERO)
X_AXIS, Y_AXIS, Z_AXIS = (ONE, ZERO, ZERO), (ZERO, ONE, ZERO), (ZERO, ZERO, ONE)
IDENTITY = (X_AXIS, Y_AXIS, Z_AXIS)


def verify_parameter_cover():
    # k >= 9 follows by sin(pi/k) < pi/k and pi < 22/7.
    assert BOXES[0][0] == 0
    for left, right in pairwise(BOXES[:4]):
        assert left[1] == right[0]
    assert Fraction(22, 63) < Fraction(BOXES[3][1], 10000)
    # The first roots for k=7,5,3. From the multiple-angle identities,
    # each polynomial has precisely one root between zero and the cutoff.
    for row, (k, sine, _, _) in zip(BOXES[4:], EXAMPLES, strict=True):
        poly, cutoff = {
            7: (lambda x: 64 * x**6 - 112 * x**4 + 56 * x**2 - 7, Fraction(1, 2)),
            5: (lambda x: 16 * x**4 - 20 * x**2 + 5, Fraction(3, 4)),
            3: (lambda x: 4 * x**2 - 3, Fraction(1)),
        }[k]
        lo, hi = (Fraction(value, 10000) for value in row[:2])
        a, b = (Fraction(sine + sign, 10**14) for sign in (-1, 1))
        assert 0 < lo < a < b < hi < cutoff and poly(a) * poly(b) < 0


def scaled_bounds(lo, hi):
    assert lo <= hi
    return Interval(
        Interval.enclose(Fraction(lo, 10000)).lo,
        Interval.enclose(Fraction(hi, 10000)).hi,
    )


def bisect(a):
    m = (a.lo + a.hi) // 2
    assert a.lo < m < a.hi
    return Interval(a.lo, m), Interval(m, a.hi)


def add(a, b):
    return tuple(x + y for x, y in zip(a, b, strict=True))


def scale(v, a):
    return tuple(x * a for x in v)


def rotate(matrix, v):
    return tuple(dot(row, v, ZERO) for row in matrix)


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def multiply(m, n):
    return tuple(tuple(dot(row, col, ZERO) for col in transpose(n)) for row in m)


@lru_cache(maxsize=4096)
def link(h):
    # tile() advances between the left alkene carbons. Change origin to
    # the center of each double bond so reversal is a linear reflection.
    matrix, step = tile(Jet(h), 1)
    m = tuple(tuple(cell.value for cell in row) for row in matrix)
    left_step = tuple(z.value for z in step)
    advance = add(
        left_step, scale(add(rotate(m, X_AXIS), (-ONE, ZERO, ZERO)), HALF_DOUBLE)
    )
    return m, advance


def half_sector(x, y, z):
    # P z_axis is the normal of the reflected symmetry plane.
    d, n = ORIGIN, Z_AXIS
    for value in (z, y, x):
        m, advance = link(value)
        d = add(advance, rotate(m, d))
        n = rotate(m, n)
    return n, d


@dataclass(frozen=True)
class Square:
    sine: Interval
    x: Interval
    y: Interval
    z: Interval
    matrix: tuple

    @classmethod
    def from_row(cls, row):
        lo, hi, x, y, w, z, a, b, c, d = row
        assert a * d != b * c and w > 0
        return cls(
            scaled_bounds(lo, hi),
            scaled_bounds(x - w, x + w),
            scaled_bounds(y - w, y + w),
            scaled_bounds(z, z),
            (
                (Interval.enclose(a), Interval.enclose(b)),
                (Interval.enclose(c), Interval.enclose(d)),
            ),
        )

    def signs(self, n, d):
        norm = (d[0] * d[0] + d[2] * d[2]).sqrt()
        coefficient = self.sine * norm.reciprocal()
        # Factor the one common parameter before evaluating the interval.
        return tuple(
            a * n[2] + b * n[0] - coefficient * (a * d[2] + b * d[0])
            for a, b in self.matrix
        )

    def check_faces(self):
        count = 0
        for axis, side in product((0, 1), (-1, 1)):
            fixed, free = (self.x, self.y) if axis == 0 else (self.y, self.x)
            # The rational side lies between the endpoint rounded outward
            # and its immediate neighbour on the dyadic grid.
            pin = (
                Interval(fixed.lo, fixed.lo + 1)
                if side < 0
                else Interval(fixed.hi - 1, fixed.hi)
            )
            stack = [(free, 0)]
            while stack:
                q, depth = stack.pop()
                x, y = (pin, q) if axis == 0 else (q, pin)
                n, d = half_sector(x, y, self.z)
                f = self.signs(n, d)[axis]
                if (side > 0 and f.lo > 0) or (side < 0 and f.hi < 0):
                    count += 1
                else:
                    assert depth < 16, (axis, side, depth, f)
                    stack.extend((piece, depth + 1) for piece in bisect(q))
        return count


def transformed(link_data, seam=False, reverse=False):
    m, step = link_data
    if seam:
        # Flip the transverse convention once at each sector boundary.
        m = tuple((u, -v, -w) for u, v, w in m)
    if reverse:
        m = transpose(m)
        step = scale(rotate(m, step), -ONE)
    return m, step


def chain(links, center, direction):
    """Trace at most six links from a central axis in either direction."""
    frame, position = IDENTITY, ORIGIN
    result = [(frame, position)]
    for step in range(6):
        i = (center + step if direction > 0 else center - step - 1) % 6
        m, t = transformed(links[i], seam=i == 5, reverse=direction < 0)
        position = add(position, rotate(frame, t))
        frame = multiply(frame, m)
        result.append((frame, position))
    return result


def carbon_sites(pose):
    frame, position = pose
    u, v, _ = transpose(frame)
    axis = AXIAL + HALF_DOUBLE
    for index, length in enumerate((-axis, -HALF_DOUBLE, HALF_DOUBLE, axis)):
        base = add(position, scale(u, length))
        for height in (-HEIGHT, HEIGHT) if index in (0, 3) else (ZERO,):
            yield index, add(base, scale(v, height))


def lower_distance_sq(a, b):
    # Exact squared lower bound for any two axis-aligned boxes.
    return sum(max(0, x.lo - y.hi, y.lo - x.hi) ** 2 for x, y in zip(a, b, strict=True))


def nearby_pairs(x, y, z):
    half = tuple(link(h) for h in (x, y, z))
    links = half + half[::-1]
    for center in range(6):
        left = chain(links, center, -1)
        right = chain(links, center, 1)
        for gap in range(1, 12):
            first = left[gap // 2]
            last = right[(gap + 1) // 2]
            # Each carbon is <2 angstroms from its double-bond center.
            if lower_distance_sq(first[1], last[1]) > (9 * SCALE) ** 2:
                continue
            for (i, a), (j, b) in product(carbon_sites(first), carbon_sites(last)):
                bonds = 4 * gap + j - i
                if bonds >= 3:
                    yield bonds, a, b


def check_nearby(x, y, z):
    for bonds, a, b in nearby_pairs(x, y, z):
        threshold = 5 if bonds == 3 else 7
        if 4 * lower_distance_sq(a, b) <= (threshold * SCALE) ** 2:
            return False
    return True


def check_interior(square):
    stack = [(square.x, square.y, 0)]
    accepted = 0
    while stack:
        x, y, depth = stack.pop()
        _, d = half_sector(x, y, square.z)
        # The normal and displacement vary continuously where these
        # square roots and denominators are strictly positive.
        dxz = d[0] * d[0] + d[2] * d[2]
        # For k=3 every sector is a neighbour of every other sector.
        spacing = square.sine.lo > 8 * SCALE // 10 or 25 * dxz.lo > 2601 * SCALE
        if dxz.lo > 0 and spacing and check_nearby(x, y, square.z):
            accepted += 1
            continue
        assert depth < 14, (x, y, square.z, depth)
        stack.extend((u, v, depth + 1) for u, v in product(bisect(x), bisect(y)))
    return accepted


def narrow_check(example, row):
    k, sine, x, y = example
    parent = Square.from_row(row)

    def around(value, radius, denominator):
        return Interval(
            Interval.enclose(Fraction(value - radius, denominator)).lo,
            Interval.enclose(Fraction(value + radius, denominator)).hi,
        )

    box = Square(
        around(sine, 1, 10**14),
        around(x, 20, 10**12),
        around(y, 20, 10**12),
        parent.z,
        parent.matrix,
    )
    for small, large in ((box.x, parent.x), (box.y, parent.y), (box.sine, parent.sine)):
        assert large.lo <= small.lo <= small.hi <= large.hi
    box.check_faces()
    _, d = half_sector(box.x, box.y, box.z)
    # Distant sectors are > 4.7 Å apart for these specific boxes.
    assert k == 3 or 4 * (d[0] * d[0] + d[2] * d[2]).lo > 441 * SCALE
    minima = {3: (100 * SCALE, 100 * SCALE), 4: (100 * SCALE, 100 * SCALE)}
    for bonds, a, b in nearby_pairs(box.x, box.y, box.z):
        index = min(bonds, 4)
        lo = isqrt(lower_distance_sq(a, b))
        hi = (
            isqrt(
                sum(
                    max(abs(u.hi - v.lo), abs(v.hi - u.lo)) ** 2
                    for u, v in zip(a, b, strict=True)
                )
            )
            + 1
        )
        prev_lo, prev_hi = minima[index]
        minima[index] = (min(lo, prev_lo), min(hi, prev_hi))
    # Same-axis flank pairs have axial separation 2.84. Omitted
    # distant sectors and any pairs skipped by the 9 Å test are farther.
    assert 100 * minima[3][1] < 284 * SCALE and 10 * minima[4][1] < 47 * SCALE
    reports = []
    for lo, hi in minima.values():
        bound = lo * 10**5 // SCALE
        assert hi * 10**5 < (bound + 1) * SCALE
        reports.append(f"[{bound / 1e5:.5f}, {(bound + 1) / 1e5:.5f}]")
    print(
        f"{6 * k} axes: nearest pairs at three and at least four bonds "
        f"fall in {reports[0]} and {reports[1]} Å."
    )


def main():
    verify_parameter_cover()
    for row in BOXES:
        square = Square.from_row(row)
        count = square.check_faces()
        accepted = check_interior(square)
        print(
            f"{row[:2]} / 10000: {count} face intervals, {accepted} verified boxes.",
            flush=True,
        )
    for example, row in zip(EXAMPLES, BOXES[4:], strict=True):
        narrow_check(example, row)
    print(
        "Every odd k ≥ 3: the 6k-axis construction closes, and all carbon pairs "
        "at graph distance 3 exceed 2.5 Å, distance ≥ 4 exceed 3.5 Å."
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to replay this certificate.")
    main()
