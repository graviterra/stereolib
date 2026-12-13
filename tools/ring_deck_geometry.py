"""One three-bond cell for all indexed methyl readings on even cycles.

All bounds use outward integer intervals. The affine step is a rotoreflection.
The two templates are transported as complete cells, including hydrogens.
"""

from itertools import combinations, product
from math import isqrt
from typing import NamedTuple

from flexible_eighteen import ONE, SQRT3, A, B, Point, distance2
from flexible_six import SCALE, Interval, require

ZERO = 0 * ONE
O = Point(ZERO, ZERO, ZERO)


class Atom(NamedTuple):
    point: Point
    owner: int  # ring 0..2, methyl 3
    hydrogen: int
    state: int  # local template, -1 means present in both


class Cell(NamedTuple):
    step: Point
    cosine: Interval
    sine: Interval
    atoms: tuple[Atom, ...]

    def move(self, p):
        c, s = self.cosine, self.sine
        return self.step + Point(c * p.x - s * p.y, s * p.x + c * p.y, -p.z)

    def template(self, state):
        return [atom for atom in self.atoms if atom.state in (-1, state)]


def sin_half(m):
    """Exact algebraic enclosures of sin(pi/m) for the short replays."""
    if m == 8:
        return (2 - (2 * ONE).root()).root() / 2
    if m == 10:
        return ((5 * ONE).root() - 1) / 4
    if m == 12:
        return (2 - SQRT3).root() / 2
    if m == 18:
        # sin(pi/18) is the unique root of 6x-8x^3-1 on (0,1/2).
        s = Interval(1736481776, 1736481777)

        def residual(a):
            return 6 * a * SCALE**2 - 8 * a**3 - SCALE**3

        require(
            0 < s.lo < s.hi < SCALE // 2 and residual(s.lo) < 0 < residual(s.hi),
            "cubic root",
        )
        return s
    if m == 24:
        return (2 - (2 + SQRT3).root()).root() / 2
    raise ValueError("supported sizes: 8,10,12,18,24")


def build(s, short=None, *, z_offset=ZERO):
    """At 8 and 10 use a skew cell. For even m >= 12 use symmetric rays."""
    if not isinstance(z_offset, Interval) or z_offset.lo > z_offset.hi:
        raise ValueError("expected an ordered interval for the z offset")
    if short is not None and z_offset != ZERO:
        raise ValueError("z offset applies only to the symmetric cell")
    c = (1 - s * s).root()
    cos, sin = 1 - 2 * s * s, 2 * c * s
    if short is None:
        z = (55 - 12 * s - 8 * s * s) / 100 + z_offset
        a, b = (2 * ONE / 3).root(), (ONE / 3 - z * z).root()
        h, j = a * c + b * s, b * c - a * s
        d = h * h + z * z
        r = (d - ONE / 9).root()
        u = Point(h, j, z)
        v = Point((h / 3 + z * r) / d, ZERO, (z / 3 - h * r) / d)
        w = Point(h, -j, z)
        # Bit zero uses staggered H. Bit one uses the eclipsed set.
        tangents = ZERO, SQRT3 / 3
    else:
        ax, by, f, g = {8: (548, -188, -78, 112), 10: (540, -255, -73, 29)}[short]
        a, b = ax * ONE / 1000, by * ONE / 1000
        u = Point((1 - a * a).root(), ZERO, a)
        x = (ONE / 3 - a * b) / u.x
        v = Point(x, -(1 - b * b - x * x).root(), b)
        t = Point(cos * u.x, sin * u.x, -a)
        dot = v.x * t.x + v.y * t.y + v.z * t.z
        w = (v + t) / (3 * (1 + dot)) + v.cross(t) * (
            (1 - (2 * ONE / 9) / (1 + dot)) / (1 - dot * dot)
        ).root()
        # The incoming forward vector is the negative of the previous ligand.
        tangents = g * ONE / 1000, f * ONE / 1000

    step = (u + v + w) * A
    require((step.x * step.x + step.y * step.y).lo > 350**2 * SCALE, "short stride")
    center = Point(s * step.x - c * step.y, s * step.y + c * step.x, ZERO)
    incoming = Point(cos * w.x + sin * w.y, cos * w.y - sin * w.x, -w.z)
    atoms = []
    for i, (p, back, out) in enumerate(
        zip(
            (O, u * A, (u + v) * A),
            (O - incoming, O - u, O - v),
            (u, v, w),
            strict=True,
        )
    ):
        require((p * (2 * s) - center).cross(out).z.lo > 0, "projection folds")
        atoms.append(Atom(p, i, 0, -1))
        side = [(back.cross(out) * (q * SQRT3) - back - out) / 2 for q in (1, -1)]
        for bit, ray in enumerate(side):
            atoms.append(Atom(p + ray * B, i, 1, -1 if i else 1 - bit))
            if i:
                continue
            me = ray * A
            atoms.append(Atom(me, 3, 0, bit))
            t = tangents[bit]
            co, si = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
            for other in (back, out, side[1 - bit]):
                # Rotate -other about ray by 2 atan(t), ray . other = -1/3.
                direction = ray * ((1 - co) / 3) - other * co - ray.cross(other) * si
                atoms.append(Atom(me + direction * B, 3, 1, bit))

    for atom in atoms:
        radius2 = sum(max(abs(k.lo), abs(k.hi)) ** 2 for k in atom.point)
        require(radius2 < (315 * SCALE) ** 2, "large cell")
    return Cell(step, cos, sin, tuple(atoms))


def graph_distance(a, b, k):
    """Carbon path along the listed cells, with leaf edges. Distinct owners only."""
    l, r = a.owner, b.owner
    return abs(3 * k + r % 3 - l % 3) + (l == 3) + (r == 3) + a.hydrogen + b.hydrogen


def verify(cell, hh):
    """Every possible contact in one cell or between cells 1,2,3 steps apart."""
    minima = [None] * 3
    other = cell.atoms
    for k in range(4):
        if k:
            other = [atom._replace(point=cell.move(atom.point)) for atom in other]
        pairs = product(cell.atoms, other) if k else combinations(cell.atoms, 2)
        for a, b in pairs:
            if not k:
                if a.owner == b.owner:
                    continue
                if -1 not in (a.state, b.state) and a.state != b.state:
                    continue
            if graph_distance(a, b, k) <= 2:
                continue
            n = a.hydrogen + b.hydrogen
            sq = distance2(a.point, b.point)
            require(sq > ((251, 216, hh)[n] * SCALE) ** 2, "short contact")
            if minima[n] is None or sq < minima[n]:
                minima[n] = sq
    return tuple(isqrt(sq) * 1000 // SCALE for sq in minima)


def certify(interval, hh, *, z_offset=ZERO):
    try:
        return [verify(build(interval, z_offset=z_offset), hh)]
    except ArithmeticError:
        if interval.hi - interval.lo < 10:
            raise
        left, right = interval.split()
        return certify(left, hh, z_offset=z_offset) + certify(
            right, hh, z_offset=z_offset
        )


def certificate():
    result = {}
    for m in (8, 10, 12, 18, 24):
        cell = build(sin_half(m), m if m < 12 else None)
        result[str(m)] = verify(cell, 205)
    for first, top, hh in ((12, 259, 205), (22, 143, 209)):
        checks = certify(Interval(0, top * SCALE // 1000), hh)
        result[f"even_from_{first}"] = {
            "pieces": len(checks),
            "lower_millipm": [min(col) for col in zip(*checks, strict=True)],
        }
    return result


def positions(bits):
    """Enclose complete coordinates for these small rings, in cell order."""
    m = len(bits)
    require(set(bits) <= {"0", "1"}, "binary chart required")
    base = build(sin_half(m), m if m < 12 else None)
    pts = []
    for i, b in enumerate(bits):
        for atom in base.template(int(b) ^ (i % 2)):
            p = atom.point
            for _ in range(i):
                p = base.move(p)
            pts.append(
                (3 * i + atom.owner if atom.owner < 3 else 3 * m + i, atom.hydrogen, p)
            )
    return pts


if __name__ == "__main__":
    import json

    print(json.dumps(certificate(), indent=2))
