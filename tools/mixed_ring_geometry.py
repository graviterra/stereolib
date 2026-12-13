"""Render a mixed stereochemical relation as one carbon-only projection.

Use python-flint. Output contains the carbon xy coordinates, the bond table
and the scale and error. Atom indices are the only links between coordinates
and bonds. The projection reader does not need the parts or the coefficients.
Lengths used internally are in angstroms, with integers in hundredths where
stated. A uniform interval check is in check_mixed_ring_cells.py.
"""

import json
from dataclasses import dataclass
from functools import lru_cache
from itertools import accumulate

from flint import arb, arb_mat, ctx
from mixed_ring_layout import arguments

# target x,y in hundredths of an angstrom, rotating axes (zero-based),
# and half-angle tangents in units of 10^-11. A begins in the xy plane.
SEEDS = {
    "S": (
        654,
        0,
        (2, 3, 4, 5),
        (
            -18211274254,
            -42649479835,
            18073942544,
            -104832408606,
            -11573217453,
            -124286288776,
        ),
    ),
    "T": (
        520,
        0,
        (0, 1, 3, 4),
        (-21459026727, -67006216090, 115624119270, 49717222182, -137320651954),
    ),
    "C": (
        530,
        530,
        (0, 1, 3, 4),
        (
            -18757588708,
            -122560944010,
            -129774679412,
            45159996699,
            131324633073,
            7271003309,
            -14946636374,
        ),
    ),
    "L": (490, 0, (0, 1, 2, 3), (8504785440, 90120485690, 15152448551, 166014204697)),
    "R": (
        700,
        0,
        (0, 2, 3, 4),
        (3267183171, 104891653282, 21698789655, 69950314516, -1896541383, 93003464497),
    ),
    "A": (
        595,
        0,
        (0, 1, 3, 4),
        (44364927967, 101357689838, -4392049220, -38108747570, -141102074441),
    ),
    "B": (
        595,
        0,
        (0, 1, 3, 4),
        (44294511964, 96136521295, -12072867426, -36174755438, -142438165896),
    ),
}
RANGE = 10**12
X = (1, 0, 0)
Y = (0, 1, 0)


def add(u, v):
    return tuple(a + b for a, b in zip(u, v, strict=True))


def sub(u, v):
    return tuple(a - b for a, b in zip(u, v, strict=True))


def scale(t, u):
    return tuple(t * a for a in u)


def dot(u, v):
    return sum(a * b for a, b in zip(u, v, strict=True))


def cross(u, v):
    return tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))


def rot(p, k):
    x, y, z = p
    for _ in range(k % 4):
        x, y = -y, x
    return x, y, z


def seed(kind):
    return [arb(t) / 10**11 for t in SEEDS[kind][3]]


def equations(kind, params, rise):
    x, y, active, _ = SEEDS[kind]
    c = arb(1) / 3
    s = (1 - c * c).sqrt()
    u = c if kind in "STC" else arb(1) / 2
    v = (1 - u * u).sqrt()
    if kind == "A":
        d, b = (u, -v, arb(0)), (v, u, arb(0))
    else:
        d, b = (u, arb(0), v), (v, arb(0), -u)
    steps = [d]
    for t in params:
        w = scale(1 / (1 + t * t), add(scale(1 - t * t, b), scale(2 * t, cross(d, b))))
        d, b = add(scale(c, d), scale(s, w)), sub(scale(s, d), scale(c, w))
        steps.append(d)
    m = Y if kind == "C" else X
    residual = [
        sum(row) - t
        for row, t in zip(
            zip(*steps, strict=True),
            (arb(x) / 150, arb(y) / 150, rise * 2 / 3),
            strict=True,
        )
    ]
    residual.append(dot(d, m) - c)
    cols = []
    for i in active:
        tail = tuple(map(sum, zip(*steps[i + 1 :], strict=True)))
        axis = scale(2 / (1 + params[i] ** 2), steps[i])
        cols.append([*cross(axis, tail), dot(cross(axis, d), m)])
    return arb_mat([[r] for r in residual]), arb_mat(cols).transpose(), steps


def enclose(kind, rise, bits=None):
    """Uniform box when bits is None. Otherwise a nested box for one rise."""
    if not __debug__:
        raise RuntimeError("interval certificates require assertions")
    active = SEEDS[kind][2]
    start = seed(kind)
    t = start.copy()
    broad = arb(1) / 10**8
    radius = broad if bits is None else arb(1) / 2 ** (bits + 45)
    for _ in range(1 if bits is None else bits.bit_length() + 4):
        f, jac, _ = equations(kind, t, rise)
        inv = jac.mid().inv()
        step = list(inv * f)
        if all(abs(x) < radius / 2 for x in step):
            break
        for j, x in zip(active, step, strict=True):
            t[j] = (t[j] - x).mid()
    else:
        raise ArithmeticError(f"could not enclose {kind} solution")
    box = t.copy()
    for j in active:
        box[j] += arb(0, radius)
        if bits is not None:
            assert abs(box[j] - start[j]) < broad
    _, jac, steps = equations(kind, box, rise)
    test = inv * jac
    ratios = [sum(abs(test[i, j] - int(i == j)) for j in range(4)) for i in range(4)]
    assert all(r < arb(1) / 2 for r in ratios)
    assert all(abs(v[2]) > arb("0.001") for v in steps[int(kind == "A") :])
    return steps, max(float(a.upper()) for a in ratios)


def uniform():
    return {k: enclose(k, arb(0, arb(1) / RANGE)) for k in SEEDS}


@dataclass(frozen=True)
class Particle:
    point: tuple
    parent: int
    distance: int = 0
    hydrogen: bool = False
    arm: int = 0


def arm_atoms(kind, steps, methyl=False):
    """One template in its local orientation, with a staggered methyl."""
    origin = (arb(0),) * 3
    carbon = list(
        accumulate((scale(arb(3) / 2, v) for v in steps), add, initial=origin)
    )
    H = arb(109) / 100
    for j, p in enumerate(carbon):
        yield Particle(p, j)
        if j == 0 and kind not in "STC":
            yield Particle(scale(arb(108) / 100, sub(X, steps[0])), j, 1, True)
            continue
        u = steps[j - 1] if j else X
        v = steps[j] if j < len(steps) else (Y if kind == "C" else X)
        mean = scale(arb(1) / 2, sub(u, v))
        diff = scale(arb(3).sqrt() / 2, cross(u, v))
        w, other = add(mean, diff), sub(mean, diff)
        yield Particle(add(p, scale(H, other)), j, 1, True)
        if methyl and j == 2:
            assert w[2] > arb("0.37")
            tip = add(p, scale(arb(3) / 2, w))
            yield Particle(tip, j, 1)
            for unit in (u, scale(-1, v), scale(-1, other)):
                yield Particle(add(tip, scale(H, unit)), j, 2, True)
        else:
            yield Particle(add(p, scale(H, w)), j, 1, True)


def atoms(part, steps):
    if not part.order:
        d = steps[0]
        yield from arm_atoms(part.arms[0], d, part.name == "H")
        if part.name == "Q":
            z = arb(3) * sum(v[2] for v in d) / 2
            for j, x in enumerate((803, 923), 1):
                yield Particle((arb(x) / 100, arb(0), z), len(d) + j)
        return
    l, r = part.arms
    dl, dr = steps
    x = arb(SEEDS[l][0]) / 100
    length = arb(134) / 100
    for a in arm_atoms(l, dl):
        u, v, w = a.point
        yield Particle((x - u, v, w), len(dl) - a.parent, a.distance, a.hydrogen)
    for j in range(1, part.order):
        yield Particle((x + length * j, arb(0), arb(0)), len(dl) + j)
    for a in arm_atoms(r, dr):
        u, v, w = a.point
        yield Particle(
            (x + length * part.order + u, v, w),
            len(dl) + part.order + a.parent,
            a.distance,
            a.hydrogen,
            1,
        )


def advance(part):
    """Local translation to the next block, in hundredths of an angstrom."""
    return (530, 680, 0) if part.name == "C" else (134 * part.pitch, 0, 0)


@dataclass
class Embedding:
    drawing: dict
    local: list
    tick: int
    weights: list

    def integers(self, signs):
        """Rounded xyz triples on the projection's original integer grid."""
        if len(signs) != len(self.weights) or any(
            type(s) is not int or s not in (-1, 1) for s in signs
        ):
            raise ValueError("one sign per arm required")
        prefix = [0]
        for w, s in zip(self.weights, signs, strict=True):
            prefix.append(prefix[-1] + w * s * self.tick)
        if prefix[-1]:
            raise ValueError("the arm signs do not close")
        return [
            (x, y, prefix[ref] + z * signs[arm])
            for (x, y), (ref, arm, z) in zip(
                self.drawing["xy"], self.local, strict=True
            )
        ]

    def coordinates(self, signs):
        """Floating-point approximation for visualization or chemistry readback."""
        grid = self.drawing["units_per_angstrom"]
        return [tuple(v / grid for v in p) for p in self.integers(signs)]


@lru_cache(maxsize=128)
def refined_arm(kind, w, unit, bits):
    # Called inside render's fixed work precision. Reuse interval
    # witnesses when just the reference coefficient changes.
    return enclose(kind, arb(w) / unit, bits)[0]


def render(parts, weights):
    if not __debug__:
        raise RuntimeError("certified geometry requires assertions")
    if sum(len(part.arms) for part in parts) != len(weights):
        raise ValueError("coefficient count does not match layout")
    size = sum(16 + part.order for part in parts)
    largest = max(1, abs(weights[0]), sum(map(abs, weights[1:])))
    unit = RANGE * largest
    grid = 10**30 * (size * largest) ** 2
    bits = grid.bit_length()
    xy, local, bonds, pendants = [], [], [], []
    with ctx.workprec(bits + 180):

        def rounded(x):
            value = x * grid
            out = int((value.mid() + arb(1) / 2).floor().unique_fmpz())
            assert abs(value - out) < 1
            return out

        origin = (0, 0, 0)
        turns = cursor = 0
        for part in parts:
            kinds = part.arms
            chosen = [
                refined_arm(
                    k, weights[cursor + i] * (-1 if k in "LA" else 1), unit, bits
                )
                for i, k in enumerate(kinds)
            ]
            ref = cursor + int(bool(part.order))
            base = len(xy)
            for a in sorted(atoms(part, chosen), key=lambda a: a.parent):
                if a.hydrogen:
                    continue
                x, y, z = rot(a.point, turns)
                point = [
                    rounded(x + arb(origin[0]) / 100),
                    rounded(y + arb(origin[1]) / 100),
                ]
                depth = (ref, cursor + a.arm, rounded(z))
                if a.distance:
                    pendants.append((base + a.parent, point, depth))
                    continue
                assert len(xy) == base + a.parent
                xy.append(point)
                local.append(depth)
                multiple = (
                    part.order
                    and len(chosen[0]) <= a.parent < len(chosen[0]) + part.order
                )
                order = (
                    2 if multiple else 3 if part.name == "Q" and a.parent == 8 else 1
                )
                bonds.append([len(xy) - 1, len(xy), order])
            cursor += len(kinds)
            origin = add(origin, rot(advance(part), turns))
            turns += int(part.name == "C")
        assert turns == 4 and origin == (0, 0, 0)
        bonds[-1][1] = 0
        for parent, point, depth in pendants:
            bonds.append([parent, len(xy), 1])
            xy.append(point)
            local.append(depth)
    assert len(xy) <= size and grid % unit == 0
    drawing = {"xy": xy, "bonds": bonds, "units_per_angstrom": grid, "error": 1}
    return Embedding(drawing, local, grid // unit, weights)


if __name__ == "__main__":
    print(json.dumps(render(*arguments(__doc__)).drawing, separators=(",", ":")))
