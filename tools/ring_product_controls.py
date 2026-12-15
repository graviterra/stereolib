"""Synthetic, exact controls for ring_product_audit.py.

All sites are labelled. A complete squared-distance table identifies
translations, rotations and global reflections. Seeded coordinates are
arbitrary integer data. The grid uses orthogonal steps, not molecular
bond angles. Only distinct labels occupying the same point are counted
as collisions. No exclusion radii or energy model enter the tests.
"""

import json
from collections import Counter
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
from typing import Any, cast

if __package__:
    from .ring_product_audit import audit
    from .ring_profile_audit import Point
else:
    from ring_product_audit import audit
    from ring_profile_audit import Point

SEED = 20261215
SIZES = (16, 36, 64, 100, 160, 256, 512)
GRID = [
    (0, 0, 0),
    (1, 0, 0),
    (1, 1, 0),
    (1, 1, 1),
    (2, 1, 1),
    (2, 0, 1),
    (2, 0, 2),
    (1, 0, 2),
    (1, -1, 2),
    (1, -1, 1),
    (0, -1, 1),
    (0, 0, 1),
]


def check(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def cycle(folder: Path, xyz: list[Point]) -> dict[str, Any]:
    n = len(xyz)
    fixture = {"xyz": xyz, "edges": [(i, (i + 1) % n) for i in range(n)]}
    path = folder / "cycle.json"
    path.write_bytes(json.dumps(fixture, separators=(",", ":")).encode())
    report: dict[str, Any] = audit(path)
    (loop,) = cast(list[dict[str, Any]], report["cycles"])
    check(report["planar_blocks"] == [], "unexpected planar block")
    check(sorted(loop["centers"]) == list(range(n)), "missing star")
    check(
        report["tables_allowing_coincidences"] == loop["closing_words"],
        "single-cycle product count disagrees with joined count",
    )
    return report


def denominator(a: Point, b: Point, c: Point) -> int:
    """For primitive integer normal u the denominator is |u|²/gcd(2,|u|²).

    The products u_i u_j have gcd one. The affine term has the same
    denominator bound since the plane contains an integer point.
    """
    x, y, z = (a[i] - b[i] for i in range(3))
    p, q, r = (c[i] - b[i] for i in range(3))
    normal = (y * r - z * q, z * p - x * r, x * q - y * p)
    scale = gcd(*normal)
    length = sum((u // scale) ** 2 for u in normal)
    return length // gcd(2, length)


def seeded(folder: Path, n: int) -> dict[str, Any]:
    rng = Random(SEED)  # reset for every length, giving nested prefixes

    def draw() -> int:
        return rng.randrange(-1_000_000, 1_000_000)

    xyz = [(draw(), draw(), draw()) for _ in range(n)]
    report = cycle(folder, xyz)
    den = [denominator(xyz[i - 1], xyz[i], xyz[(i + 1) % n]) for i in range(n)]
    check(
        report["reflection_denominators"] == [den[j] for _, _, j in report["joins"]],
        "primitive normal and homogeneous matrix denominators differ",
    )
    loop = report["cycles"][0]
    check(loop["all_products_separated_by_denominators"], "spectrum test failed")
    check(report["forced_identity_edges_by_round"] == [list(range(n))], "free edge")
    check(loop["enumerated_edges"] == [] and loop["closing_words"] == 1, "closure")
    return {
        "labels": n,
        "sha256": report["sha256"],
        "denominators_checked": len(den),
        "distinct_products_by_divisibility": 1 << n,
        "nonempty_words_enumerated": loop["words"] - 1,
        "tables": loop["closing_words"],
    }


def squared(a: Point, b: Point) -> int:
    return sum((x - y) ** 2 for x, y in zip(a, b, strict=True))


def table(xyz: list[Point]) -> tuple[int, ...]:
    return tuple(squared(a, b) for a, b in combinations(xyz, 2))


def readings(xyz: list[Point]) -> list[int]:
    n = len(xyz)
    return [squared(xyz[i], xyz[(i + d) % n]) for i in range(n) for d in (1, 2, 3)]


def moment(folder: Path, k: int) -> dict[str, Any]:
    """Flip heights at multiples of four, fixing the first global sign."""
    witnesses = [
        [(i, i * i, signs[i // 4] if i % 4 == 0 else 0) for i in range(4 * k)]
        for signs in product((1, -1), repeat=k)
        if signs[0] == 1
    ]
    reference = witnesses[0]
    loop = cycle(folder, reference)["cycles"][0]
    for xyz in witnesses:
        check(readings(xyz) == readings(reference), "lift changes a local reading")
    size = len({table(xyz) for xyz in witnesses})
    check(size == len(witnesses) == loop["closing_words"], "moment table mismatch")
    check(loop["distinct_products"] == {2: 240, 3: 3600}[k], "moment spectrum")
    return {
        "labels": len(reference),
        "ordered_products": loop["words"],
        "distinct_products": loop["distinct_products"],
        "closing_words": loop["closing_words"],
        "injective_tables": size,
    }


def walk(signs: tuple[int, ...]) -> list[Point]:
    xyz = []
    pos = [0, 0, 0]
    for i, sign in enumerate(signs):
        xyz.append((pos[0], pos[1], pos[2]))
        pos[i % 3] += sign
    check(pos == [0, 0, 0], "open walk")
    return xyz


def grid_family(k: int) -> dict[str, Any]:
    """Enumerate the balanced sign strings for a 6k-step orthogonal ring.

    Squared distances 1,2,3 force each three consecutive increments to
    be orthonormal. Fix the first three to x,y,z by a global isometry.
    The next vector must be ±x, then ±y, ±z and so on. Closure requires
    k positive steps per axis, one already fixed. Distinct sign strings
    give distinct tables because the first four points fix the frame.
    """
    axis = [(1,) + s for s in product((1, -1), repeat=2 * k - 1) if sum(s) == -1]
    sites: Counter[int] = Counter()
    joint: Counter[tuple[int, int]] = Counter()
    tables = set()
    injective = []
    for three in product(axis, repeat=3):
        signs = tuple(s for triple in zip(*three, strict=True) for s in triple)
        xyz = walk(signs)
        occupancy = Counter(xyz)
        size = len(occupancy)
        sites[size] += 1
        joint[size, sum(comb(m, 2) for m in occupancy.values())] += 1
        if k == 2:
            check(readings(xyz) == [1, 2, 3] * 12, "incorrect grid readings")
            tables.add(table(xyz))
            if size == 12:
                injective.append("".join("+" if s == 1 else "-" for s in signs))
    closed = comb(2 * k - 1, k - 1) ** 3
    check(sites.total() == closed, "closed-walk count")
    check(sites[6 * k] == {1: 1, 2: 2, 3: 81, 4: 1516}[k], "injective grid count")
    result: dict[str, Any] = {
        "labels": 6 * k,
        "closed_tables": closed,
        "tables_by_number_of_distinct_sites": dict(sorted(sites.items())),
        "distinct_sites_coincident_pairs_tables": [
            [size, pairs, count] for (size, pairs), count in sorted(joint.items())
        ],
        "injective_tables": sites[6 * k],
    }
    if k == 2:
        check(len(tables) == closed and table(GRID) in tables, "grid table mismatch")
        check(sites == {6: 1, 9: 6, 10: 6, 11: 12, 12: 2}, "grid histogram")
        result["injective_signs"] = injective
    return result


def grid(folder: Path) -> dict[str, Any]:
    check(readings(GRID) == [1, 2, 3] * 12, "grid reference")
    loop = cycle(folder, GRID)["cycles"][0]
    family = [grid_family(k) for k in range(1, 5)]
    # Reflections on different axes commute. On one axis the 2k mirror
    # levels differ successively by ±1, including the final wrap. The
    # product has slope ±1. At fixed slope, the first 2k−1 partial signs
    # vary freely, yielding exactly 2k possible offsets per slope.
    check(loop["distinct_products"] == (4 * 2) ** 3, "grid product spectrum")
    check(loop["closing_words"] == family[1]["closed_tables"], "grid closure count")
    return {
        "reference_12": GRID,
        "ordered_products_12": loop["words"],
        "distinct_products_12": loop["distinct_products"],
        "closing_words_12": loop["closing_words"],
        "normalized_walk_enumeration": family,
    }


def main() -> None:
    with TemporaryDirectory() as directory:
        folder = Path(directory)
        report = {
            "seed_reset_per_cycle": SEED,
            "seeded_cycles": [seeded(folder, n) for n in SIZES],
            "moment_cycles": [moment(folder, k) for k in (2, 3)],
            "orthogonal_cycles": grid(folder),
        }
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
