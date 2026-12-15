"""Replay exact angle circuits, continuous inputs and a three-ring parity relation.

The checker reads the emitted geometric rows. It never evaluates a gate to
decide whether a row holds. Normalized points are rational directions times
positive square roots, so signed squared comparisons suffice throughout.
"""

from __future__ import annotations

import sys
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "tools"))
from ring_angle_circuit import Band, Ray, Scene, Vector, compile_circuit, lift

Point = tuple[Vector, F]
Pose = dict[str, Point]
ZERO = (F(0), F(0), F(0))


def dot(a: Vector, b: Vector) -> F:
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a: Vector, b: Vector) -> Vector:
    x, y, z = a
    u, v, w = b
    return y * w - z * v, z * u - x * w, x * v - y * u


def sub(a: Vector, b: Vector) -> Vector:
    return a[0] - b[0], a[1] - b[1], a[2] - b[2]


def fits(signed_square: F, band: Band) -> bool:
    """Compare x |x| to each endpoint q |q|, retaining open endpoints."""
    for side, flag in (("lower", "openLeft"), ("upper", "openRight")):
        if side in band:
            q = F(band[side])
            margin = signed_square - q * abs(q)
            if side == "upper":
                margin = -margin
            if margin < 0 or (margin == 0 and band.get(flag, False)):
                return False
    return True


def decode(scene: Scene, rays: dict[str, Ray]) -> Pose:
    """Check the complete site list and injectivity, including antipodes."""
    if len(scene["sites"]) != len(rays) or set(scene["sites"]) != set(rays):
        raise AssertionError("wrong lift domain")
    pose: Pose = {}
    by_norm: dict[F, list[Point]] = {}
    for name, ray in rays.items():
        x, y, z = map(F, ray["direction"])
        a, s = (x, y, z), F(ray["scaleSquared"])
        if s <= 0:
            raise AssertionError("nonpositive square-root factor")
        norm = s * dot(a, a)
        for b, t in by_norm.setdefault(norm, []):
            d = dot(a, b)
            if d >= 0 and d * d * s * t == norm * norm:
                raise AssertionError("coincident sites")
        by_norm[norm].append((a, s))
        pose[name] = a, s
    if pose["O"][0] != ZERO:
        raise AssertionError("expected an origin-centered lift")
    return pose


def rational(p: Pose, name: str) -> Vector:
    a, s = p[name]
    if s != 1:
        raise AssertionError("ring positions must use the rational chart")
    return a


def geometry(left: Vector, a: Vector, b: Vector, right: Vector) -> str | None:
    """Apply the planar alkene test for the two supplied ligands."""
    axis, v, w = sub(b, a), sub(left, a), sub(right, b)
    if dot(cross(axis, v), w):
        return None
    value = dot(cross(axis, v), cross(axis, w))
    return "Z" if value > 0 else "E" if value < 0 else None


def holds(p: Pose, row: list) -> bool:
    """Check the exact UniversalStereo subset used by the compiler."""
    match row:
        case ["nonbond", "O", i, band]:
            a, s = p[i]
            return fits(dot(a, a) * s, band)
        case ["dot", i, "O", j, band]:
            (a, s), (b, t) = p[i], p[j]
            d = dot(a, b)
            return fits(d * abs(d) * s * t, band)
        case ["hand", "O", i, j, k, "positive"]:
            return dot(cross(p[i][0], p[j][0]), p[k][0]) > 0
        case ["bond", i, j, band]:
            a = sub(rational(p, i), rational(p, j))
            return fits(dot(a, a), band)
        case ["bend", i, center, j, band]:
            o = rational(p, center)
            a, b = sub(rational(p, i), o), sub(rational(p, j), o)
            d = dot(a, b)
            return fits(d * abs(d) / (dot(a, a) * dot(b, b)), band)
        case ["alkene", left, i, j, right, g]:
            return geometry(*(rational(p, k) for k in (left, i, j, right))) == g
        case _:
            raise AssertionError(("unexpected geometric row", row))


def meet(a: Vector, b: Vector, c: Vector, d: Vector) -> bool:
    """Check two nonzero closed segments, including parallel directions."""
    u, v, w = sub(b, a), sub(d, c), sub(c, a)
    n = cross(u, v)
    if n == ZERO:
        if cross(w, u) != ZERO:
            return False
        lo, hi = sorted((dot(w, u), dot(sub(d, a), u)))
        return lo <= dot(u, u) and hi >= 0
    return (
        dot(w, n) == 0
        and 0 <= dot(cross(w, v), n) <= dot(n, n)
        and 0 <= dot(cross(w, u), n) <= dot(n, n)
    )


def inspect_rings(scene: Scene, p: Pose) -> str:
    """Check every rim and the links connecting consecutive octagons."""
    bonds = [(row[1], row[2]) for row in scene["constraints"] if row[0] == "bond"]
    inspect_graph(p, bonds, len(scene["readouts"]))
    word = ""
    last_y = F(0)
    for readout in scene["readouts"]:
        labels = readout["ring"]
        vs = [rational(p, i) for i in labels]
        if len(vs) != 8 or min(v[1] for v in vs) <= last_y:
            raise AssertionError("wrong ring size or overlapping slabs")
        last_y = max(v[1] for v in vs)
        for i, name in enumerate(labels):
            bonds.remove((name, labels[(i + 1) % 8]))
            edge = sub(vs[i], vs[(i + 1) % 8])
            if dot(edge, edge) != (F(67, 50) if i == 1 else F(3, 2)) ** 2:
                raise AssertionError("wrong ring edge length")
        symbol = geometry(*vs[:4])
        if symbol is None:
            raise AssertionError("degenerate readout")
        word += symbol
    for i, j in bonds:
        edge = sub(rational(p, j), rational(p, i))
        if edge[1] <= 0 or dot(edge, edge) != F(9, 4):
            raise AssertionError("wrong link direction or length")
    return word


def inspect_graph(p: Pose, bonds: list[tuple[str, str]], rings: int) -> None:
    """Check connectivity, degree, size and every nonincident bond pair."""
    if not rings and not bonds:
        return
    adj: dict[str, set[str]] = {}
    for i, j in bonds:
        adj.setdefault(i, set()).add(j)
        adj.setdefault(j, set()).add(i)
    if len(adj) != 8 * rings + 4 * (rings - 1) or len(bonds) != 8 * rings + 5 * (
        rings - 1
    ):
        raise AssertionError("wrong bond graph size")
    seen: set[str] = set()
    stack = [next(iter(adj))]
    while stack:
        node = stack.pop()
        if node not in seen:
            seen.add(node)
            stack.extend(adj[node] - seen)
    if len(seen) != len(adj) or max(map(len, adj.values())) > 3:
        raise AssertionError("wrong bond graph connectivity or degree")
    for (i, j), (k, l) in combinations(bonds, 2):
        if len({i, j, k, l}) == 4 and meet(*(rational(p, a) for a in (i, j, k, l))):
            raise AssertionError("nonincident bonds meet")


def replay(data: dict, inputs: list[int | str], expected: bool) -> str:
    scene = compile_circuit(data)
    p = decode(scene, lift(data, inputs))
    failed = [row for row in scene["constraints"] if not holds(p, row)]
    if expected == bool(failed):
        raise AssertionError((inputs, expected, failed[:2]))
    if not expected:
        return ""
    # Squared distance at least one iff delta >= 2 dot(a,b) sqrt(st).
    for (a, s), (b, t) in combinations(p.values(), 2):
        delta = s * dot(a, a) + t * dot(b, b) - 1
        d = dot(a, b)
        if delta * abs(delta) < 4 * d * abs(d) * s * t:
            raise AssertionError("unit separation violated")
    return inspect_rings(scene, p)


def continuous() -> None:
    """A quarter circle with one open and one closed end, plus a cubic."""
    arc = {
        "gates": [
            ["var"],
            ["var"],
            ["*", 0, 0],
            ["*", 1, 1],
            ["+", 2, 3],
            ["const", -1],
            ["+", 4, 5],
            ["const", 0],
            ["const", 1],
        ],
        "tests": [[6, "="], [0, ">"], [1, ">="], [7, "<="], [5, "<"], [8, ">"]],
    }
    for k in range(-20, 21):
        t = F(k, 13)
        x, y = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
        replay(arc, [str(x), str(y)], x > 0 and y >= 0)
    replay(arc, ["3/5", "4/5"], True)
    replay(arc, ["3/5", str(F(4, 5) + F(1, 10**80))], False)
    cubic = {
        "gates": [
            ["var"],
            ["*", 0, 0],
            ["*", 0, 1],
            ["const", -1],
            ["*", 3, 0],
            ["+", 2, 4],
        ],
        "tests": [[5, "="]],
    }
    for x in (-3, -1, 0, 1, 3, "1/2"):
        replay(cubic, [x], F(x) ** 3 == F(x))
    for relation, ok in (
        ("=", True),
        (">", False),
        ("<", False),
        ("<=", True),
        (">=", True),
    ):
        replay({"gates": [["var"]], "tests": [[0, relation]]}, [0], ok)


def parity() -> list[str]:
    """Read z = xy on three independently closed eight-site rings."""
    gates = [["var"], ["var"], ["*", 0, 1]]
    free = {"gates": gates, "readouts": [[i, None] for i in range(3)]}
    scene = compile_circuit(free)
    if (len(scene["sites"]), len(scene["constraints"])) != (66, 259):
        raise AssertionError("published parity counts changed")
    words = []
    for x, y in product((-1, 1), repeat=2):
        word = replay(free, [x, y], True)
        if word != "".join("Z" if v == 1 else "E" for v in (x, y, x * y)):
            raise AssertionError("alkene geometry disagrees with arithmetic")
        words.append(word)
        for request in product("EZ", repeat=3):
            data = {
                "gates": gates,
                "readouts": [[i, letter] for i, letter in enumerate(request)],
            }
            replay(data, [x, y], tuple(word) == request)
    for x in (0, "1/2", -2):
        replay(free, [x, 1], False)
    if set(words) != {"ZZZ", "ZEE", "EZE", "EEZ"}:
        raise AssertionError(words)
    return sorted(words)


def malformed() -> None:
    bad = (
        {},
        {"gates": None},
        {"gates": [["+", 0, 0]]},
        {"gates": [["const", True]]},
        {"gates": [["const", 2]]},
        {"gates": [["var"], ["*", False, 0]]},
        {"gates": [["var"]], "tests": [[0, "!="]]},
        {"gates": [["var"]], "readouts": [[0, "e"]]},
        {"gates": [["var"]], "readouts": [[1, None]]},
    )
    for data in bad:
        try:
            compile_circuit(data)
        except ValueError:
            continue
        raise AssertionError(data)
    for params in ([], [0, 1], [True], [1.0], ["nonsense"]):
        try:
            lift({"gates": [["var"]]}, params)
        except ValueError:
            continue
        raise AssertionError(params)


def oversized() -> None:
    """The optional export should diagnose oversized inputs and computed rays."""
    limit = sys.get_int_max_str_digits()
    if not limit:
        return
    gates = [["var"]]
    for i in range(limit.bit_length() + 3):
        gates.append(["*", i, i])
    compile_circuit({"gates": gates})
    for program, value in (
        (gates[:1], "1" * (limit + 1)),
        (gates[:1], f"1e{limit + 1}"),
        (gates[:1], "1" + "0" * (limit // 2 + 1)),
        (gates, 2),
    ):
        try:
            lift({"gates": program}, [value])
        except ValueError as exc:
            if "modest rational inputs" in str(exc) and "omit --lift" in str(exc):
                continue
            raise AssertionError("missing export advice") from exc
        raise AssertionError("oversized lift escaped detection")
    if sys.get_int_max_str_digits() != limit:
        raise AssertionError("global decimal limit changed")


def main() -> None:
    malformed()
    oversized()
    continuous()
    words = parity()
    print("Exact angular replay passed. Three-ring words", *words)


if __name__ == "__main__":
    main()
