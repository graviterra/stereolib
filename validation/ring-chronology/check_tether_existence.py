"""Certify odd-transport closures at 10 through 20 axes using exact integer bounds.

The two choices of each methylene tether share fixed alkene axes.
For the regular local transfer, h is the signed component of the initial
axis on e cross v. All its formulae are algebraic. Each certificate supplies
h times 10^16, one choice of square-root sign per transfer, and six indices
to vary. At these six coordinates, a preconditioned fixed-point map is
strictly contracting into the interior of a 10^-12-radius closed cube.

Only the standard library is required. The proof uses integer interval
arithmetic with outward rounding, exact rational matrix inversion and
forward derivatives. Float conversions are confined to the printed report.
"""

import argparse
import csv
import json
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
from math import isqrt
from pathlib import Path

DATA = Path(__file__).resolve().parents[2] / "docs/papers/data/tetrahedral-tethers"
SCALE = 1 << 160
SIZE = 6
RADIUS = Fraction(1, 10**12)


@dataclass(frozen=True)
class Interval:
    """Closed interval [lo/SCALE, hi/SCALE]."""

    lo: int
    hi: int

    @classmethod
    def enclose(cls, number):
        scaled = Fraction(number) * SCALE
        return cls(scaled.__floor__(), scaled.__ceil__())

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        ends = [x * y for x, y in product((self.lo, self.hi), (other.lo, other.hi))]
        return Interval(min(ends) // SCALE, -(-max(ends) // SCALE))

    def reciprocal(self):
        assert self.lo > 0
        return Interval(SCALE**2 // self.hi, -(-(SCALE**2) // self.lo))

    def sqrt(self):
        assert self.lo > 0
        return Interval(isqrt(SCALE * self.lo), isqrt(SCALE * self.hi) + 1)

    def magnitude(self):
        return Fraction(max(-self.lo, self.hi), SCALE)


ZERO = Interval.enclose(0)
ONE = Interval.enclose(1)


@dataclass(frozen=True)
class Jet:
    """An interval value and its six interval partial derivatives."""

    value: Interval
    grad: tuple[Interval, ...] = (ZERO,) * SIZE

    def __add__(self, other):
        return Jet(
            self.value + other.value,
            tuple(a + b for a, b in zip(self.grad, other.grad, strict=True)),
        )

    def __neg__(self):
        return Jet(-self.value, tuple(-d for d in self.grad))

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        return Jet(
            self.value * other.value,
            tuple(
                a * other.value + self.value * b
                for a, b in zip(self.grad, other.grad, strict=True)
            ),
        )

    def __truediv__(self, other):
        inv = other.value.reciprocal()
        quotient = self.value * inv
        return Jet(
            quotient,
            tuple(
                (a - quotient * b) * inv
                for a, b in zip(self.grad, other.grad, strict=True)
            ),
        )

    def sqrt(self):
        root = self.value.sqrt()
        slope = (root + root).reciprocal()
        return Jet(root, tuple(d * slope for d in self.grad))


def constant(x):
    return Jet(Interval.enclose(x))


def tile(h, sine_sign):
    """Return a proper relative frame (columns U,V,U cross V) and displacement."""
    one = constant(1)
    a = constant(Fraction(3, 4))
    k = constant(Fraction(15, 4))
    lsq = constant(Fraction(9, 4))
    g = (one - h * h).sqrt()
    ag = a * g
    r = ag + (k + ag * ag).sqrt()
    forward = k / r
    c = one - (lsq - forward * forward) / (constant(2) * (lsq - ag * ag))
    s = constant(sine_sign) * (one - c * c).sqrt()
    bend = g * h * (one + c)
    matrix = (
        (g * g - h * h * c, h * s, bend),
        (h * s, c, -g * s),
        (-bend, g * s, g * g * c - h * h),
    )
    step = (constant(Fraction(67, 50)) + r * g, constant(0), -r * h)
    return matrix, step


def dot(left, right, zero):
    return sum((a * b for a, b in zip(left, right, strict=True)), zero)


def trace(certificate, radius):
    h_scaled, signs, free = (
        certificate[key] for key in ("h_scaled", "sine_signs", "free")
    )
    assert len(set(free)) == len(free) == SIZE and set(free) <= set(
        range(len(h_scaled))
    )
    assert all(sign in (-1, 1) for sign in signs)
    frame = [[constant(int(i == j)) for j in range(3)] for i in range(3)]
    position = [constant(0)] * 3
    history = []
    for i, (scaled, sign) in enumerate(zip(h_scaled, signs, strict=True)):
        x = Fraction(scaled, 10**16)
        delta = radius if i in free else 0
        bounds = Interval(
            Interval.enclose(x - delta).lo, Interval.enclose(x + delta).hi
        )
        h = Jet(bounds, tuple(ONE if i == j else ZERO for j in free))
        turn, step = tile(h, sign)
        advance = [dot(row, step, constant(0)) for row in frame]
        axes = [[row[j].value for row in frame] for j in (0, 1)]
        history.append((*axes, [z.value for z in position], [z.value for z in advance]))
        position = [z + d for z, d in zip(position, advance, strict=True)]
        frame = [
            [dot(row, col, constant(0)) for col in zip(*turn, strict=True)]
            for row in frame
        ]
    # Orthonormality then forces the terminal frame to be diag(1,-1,-1)
    # whenever the three lower triangular entries vanish.
    assert frame[0][0].value.lo > 0 and frame[1][1].value.hi < 0
    return position + [frame[1][0], frame[2][0], frame[2][1]], history


def inverse_midpoint(equations):
    """Exact rational Gauss–Jordan inverse, rounded outward only on return."""
    rows = [
        [Fraction(d.lo + d.hi, 2 * SCALE) for d in eq.grad]
        + [Fraction(i == j) for j in range(SIZE)]
        for i, eq in enumerate(equations)
    ]
    for i in range(SIZE):
        pivot = next(j for j in range(i, SIZE) if rows[j][i])
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = [v / rows[i][i] for v in rows[i]]
        for j in range(SIZE):
            if i != j:
                rows[j] = [
                    a - rows[j][i] * b for a, b in zip(rows[j], rows[i], strict=True)
                ]
    return [[Interval.enclose(x) for x in row[SIZE:]] for row in rows]


def contraction(certificate):
    center, _ = trace(certificate, 0)
    box, history = trace(certificate, RADIUS)
    inverse = inverse_midpoint(center)
    correction = max(
        dot(row, [eq.value for eq in center], ZERO).magnitude() for row in inverse
    )
    columns = list(zip(*(eq.grad for eq in box), strict=True))
    lipschitz = max(
        sum(
            ((ONE if i == j else ZERO) - dot(row, col, ZERO)).magnitude()
            for j, col in enumerate(columns)
        )
        for i, row in enumerate(inverse)
    )
    # For T(x)=x−C F(x), these are ||T(x0)−x0||∞ and sup ||T'(x)||∞.
    assert lipschitz < 1 and correction + lipschitz * RADIUS < RADIUS
    return correction, lipschitz, history


def geometric_checks(history, rows):
    """Enclose every frame and every compatible pair of carbon positions."""
    n = len(history)
    assert len(rows) == n
    positions = []
    axial = Interval.enclose(Fraction(3, 4))
    height = Interval.enclose(Fraction(27, 16)).sqrt()
    double = Interval.enclose(Fraction(67, 50))
    max_error = Fraction(0)
    for i, ((u, v, p, advance), row) in enumerate(zip(history, rows, strict=True)):
        assert int(row["axis"]) == i + 1
        following = history[(i + 1) % n][0]
        d = [
            step - (double + axial) * a - axial * b
            for step, a, b in zip(advance, u, following, strict=True)
        ]
        for prefix, vector in (("u", u), ("v", v), ("D", d)):
            for axis, coord in zip("xyz", vector, strict=True):
                ref = Interval.enclose(Fraction(row[prefix + axis]))
                max_error = max(max_error, (coord - ref).magnitude())
        # At the cut the terminal transverse vector is the negative of v0.
        for k, shift in enumerate((-axial, ZERO, double, double + axial)):
            base = [z + shift * a for z, a in zip(p, u, strict=True)]
            opts = {}
            for s in (-1, 1) if k in (0, 3) else (0,):
                sign = -s if i == 0 and k == 0 else s
                opts[s] = [
                    z + Interval.enclose(sign) * height * b
                    for z, b in zip(base, v, strict=True)
                ]
            positions.append(opts)
    assert max_error < Fraction(1, 10**6)
    minima = {3: 100 * SCALE, 4: 100 * SCALE}
    for i, j in combinations(range(4 * n), 2):
        separation = min(j - i, 4 * n - (j - i))
        if separation < 3:
            continue
        # Each tether controls two adjacent atoms. Nonadjacent choices
        # therefore vary independently, even on the closing tether.
        for a, b in product(positions[i].values(), positions[j].values()):
            diff = [x - y for x, y in zip(a, b, strict=True)]
            lower_sq = dot(diff, diff, ZERO).lo
            for cutoff, previous in minima.items():
                if separation >= cutoff:
                    minima[cutoff] = min(previous, lower_sq)
    assert minima[3] > Fraction(5, 2) ** 2 * SCALE
    assert minima[4] > Fraction(33, 10) ** 2 * SCALE
    return max_error, [isqrt(10**12 * sq // SCALE) for sq in minima.values()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=DATA)
    args = parser.parse_args()
    certificates = json.loads((args.data / "closure-certificates.json").read_text())
    with (args.data / "frames.tsv").open(newline="") as source:
        table = list(csv.DictReader(source, delimiter="\t"))
    assert [len(c["h_scaled"]) for c in certificates] == [10, 11]
    extra = json.loads((args.data / "additional-closures.json").read_text())
    assert [len(c["h_scaled"]) for c in extra] == list(range(11, 21))
    with (args.data / "additional-frames.tsv").open(newline="") as source:
        extra_table = list(csv.DictReader(source, delimiter="\t"))
    for i, cert in enumerate(certificates + extra):
        if i == len(certificates):
            table = extra_table
        n = len(cert["h_scaled"])
        correction, slope, history = contraction(cert)
        err, distances = geometric_checks(
            history, [row for row in table if int(row["alkenes"]) == n]
        )
        if i != 1:  # The first eleven-axis frame is the distinct CIF example.
            assert distances[1] >= 3500001
            assert err < Fraction(1, 10**8)
            assert slope < Fraction(1, 10**7)
            assert correction < Fraction(1, 10**14)
        print(
            f"n={n}: radius {float(RADIUS):.1e}, correction bound ≈{float(correction):.5g}, "
            f"contraction bound ≈{float(slope):.5g}, frame error bound ≈{float(err):.5g}; "
            f"carbon distances at ≥3, ≥4 bonds ≥{distances[0] / 1e6:.6f}, {distances[1] / 1e6:.6f} Å."
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to verify the certificates.")
    main()
