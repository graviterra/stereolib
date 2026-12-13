"""A carbon skeleton with independent 120 degree rotations on a diamond lattice.

An indexed word specifies a single isotope perimeter. A dash selects the fixed
bypass, a trit one of the rotating routes. The local frames are orientations
of indexed ligand lists, including frames at symmetric sites. This is a model
of straight bonds with implicit H, not an energy or synthesis calculation.
"""

from dataclasses import dataclass
from itertools import pairwise
from pathlib import Path

Point = tuple[int, int, int]
Route = tuple[int, ...]
STEPS = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
ARM = "1012102303213021323"
BYPASS = "121212020301010121202"


def turn(point):
    """A proper third-turn around the (1,1,1) axis."""
    x, y, z = point
    return y, z, x


def walk(start, directions):
    """Alternating diamond-lattice steps from an existing vertex."""
    point = start
    yield point
    for ch in directions:
        vector = STEPS[int(ch)]
        sign = 1 if point[0] % 2 == 0 else -1
        point = tuple(a + sign * b for a, b in zip(point, vector, strict=True))
        yield point


def orientation(center, neighbors):
    """Signed volume using the last ligand as origin. Implicit H goes last."""
    if len(neighbors) == 3:
        origin = center
    elif len(neighbors) == 4:
        origin = neighbors[-1]
    else:
        raise ValueError("expected a three- or four-coordinate heavy atom")
    (a, b, c), (d, e, f), (g, h, i) = (
        tuple(x - y for x, y in zip(v, origin, strict=True)) for v in neighbors[:3]
    )
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


@dataclass(frozen=True)
class Skeleton:
    points: tuple[Point, ...]
    bonds: tuple[tuple[int, int], ...]
    routes: tuple[tuple[Route, ...], ...]
    connectors: tuple[Route, ...]

    def neighbors(self):
        adj = [[] for _ in self.points]
        for u, v in self.bonds:
            adj[u].append(v)
            adj[v].append(u)
        return tuple(tuple(sorted(v)) for v in adj)

    def frames(self):
        return {
            i: orientation(self.points[i], [self.points[j] for j in row])
            for i, row in enumerate(self.neighbors())
            if len(row) > 2
        }

    def perimeter(self, word):
        if len(word) != len(self.routes) or set(word) - set("012-"):
            raise ValueError("expected one trit or dash per block")
        result = []
        for choice, paths, connector in zip(
            word, self.routes, self.connectors, strict=True
        ):
            result.extend(paths["012-".index(choice)][:-1])
            result.extend(connector[:-1])
        return tuple(result)

    def word(self, marks):
        marked = frozenset(marks)
        word = []
        for paths in self.routes:
            choices = [i for i, route in enumerate(paths) if marked.issuperset(route)]
            if len(choices) != 1:
                raise ValueError("expected exactly one route per block")
            word.append("012-"[choices[0]])
        result = "".join(word)
        if frozenset(self.perimeter(result)) != marked:
            raise ValueError("isotopes do not mark exactly the selected perimeter")
        return result

    def turn_map(self, i):
        action = list(range(len(self.points)))
        paths = self.routes[i]
        for j in range(3):
            for a, b in zip(paths[j][2:-2], paths[(j + 1) % 3][2:-2], strict=True):
                action[a] = b
        return tuple(action)


def construct(r):
    """Return r blocks with a distinguished first connector and an outer return."""
    if type(r) is not int or r < 3:
        raise ValueError("at least three blocks required")
    lookup = {}
    edges = {}

    def path(points):
        ids = tuple(lookup.setdefault(p, len(lookup)) for p in points)
        for a, b in pairwise(ids):
            edges[min(a, b), max(a, b)] = None
        return ids

    routes = []
    connectors = []
    offsets = [0] + [-16 * i - 4 for i in range(1, r)]
    for i, z in enumerate(offsets):
        u, v = (z + 1,) * 3, (z - 4,) * 3
        arm = tuple(walk((z,) * 3, ARM))
        paths = []
        for _ in range(3):
            paths.append(path((u, *arm, v)))
            arm = tuple(map(turn, arm))
        paths.append(path(walk(u, BYPASS)))
        routes.append(tuple(paths))
        if i + 1 == r:
            # Exit axially, move clear of the blocks, then return on a
            # translated axial zigzag before closing at the first block.
            connector = (
                "103020" + "32" * 9 + "0" + "102030" * (4 * r) + "32" * 9 + "010302"
            )
        else:
            connector = "0".join("132" * (4 if i == 0 else 3))
        connectors.append(path(walk(v, connector)))
    if len(lookup) != 118 * r + 38 or len(edges) != 121 * r + 38:
        raise ArithmeticError("unexpected lattice identifications")
    return Skeleton(tuple(lookup), tuple(edges), tuple(routes), tuple(connectors))


def write_records(skeleton, table, path):
    """Write V3000 with 3D coordinates and local atom parity in index order.

    The common lattice unit is 0.89 angstrom. Two decimals are exact at
    that scale. The renderer does not ask a ring finder to enumerate all
    relevant cycles. CFG is retained even at symmetric junctions.
    """
    pts = skeleton.points
    if not table:
        raise ValueError("empty population")
    frames = skeleton.frames()
    if any(not value for value in frames.values()):
        raise ValueError("degenerate frame")
    header = (
        "Diamond cycle\n  TetraStr          3D\n\n"
        "  0  0  0  0  0  0  0  0  0  0999 V3000\nM  V30 BEGIN CTAB\n"
        f"M  V30 COUNTS {len(pts)} {len(skeleton.bonds)} 0 0 0\nM  V30 BEGIN ATOM\n"
    )
    atoms = []
    for i, (x, y, z) in enumerate(pts):
        label = f"M  V30 {i + 1} C {x * 0.89:.2f} {y * 0.89:.2f} {z * 0.89:.2f} 0"
        if i in frames:
            label += f" CFG={1 if frames[i] < 0 else 2}"
        atoms.append((label + "\n", label + " MASS=13\n"))
    tail = (
        "M  V30 END ATOM\nM  V30 BEGIN BOND\n"
        + "".join(
            f"M  V30 {j} 1 {a + 1} {b + 1}\n"
            for j, (a, b) in enumerate(skeleton.bonds, 1)
        )
        + "M  V30 END BOND\nM  V30 END CTAB\nM  END\n$$$$\n"
    )
    with Path(path).open("w", encoding="ascii", newline="\n") as stream:
        for word, count in table.items():
            if type(count) is not int or count < 1:
                raise ValueError("expected positive integer counts")
            selected = set(skeleton.perimeter(word))
            block = (
                header
                + "".join(options[i in selected] for i, options in enumerate(atoms))
                + tail
            )
            stream.writelines(block for _ in range(count))
